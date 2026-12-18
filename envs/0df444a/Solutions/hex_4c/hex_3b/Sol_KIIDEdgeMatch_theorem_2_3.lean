-- Prove2me | solution 1 for KIIDEdgeMatch.theorem_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:11:33.43418+00:00
-- url     : https://prove2.me/submissions/e99d77a9-5004-496d-a25c-e5d10ffc3032

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_7a.hex_8a.Def_KIIDEdgeMatch_Core_Algorithms

universe u
namespace KIIDEdgeMatch

open Classical

namespace SMCalc

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

/-- number of unselected edges of `M` after history `h` -/
noncomputable def T (M : Finset E) (h : List (E × Bool)) : ℝ :=
  ∑ e ∈ M, (if (e, true) ∈ h then 0 else 1)

theorem T_false (M : Finset E) (h : List (E × Bool)) (e' : E) :
    T M (h ++ [(e', false)]) = T M h := by
  unfold T
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [List.mem_append]

theorem T_true (M : Finset E) (h : List (E × Bool)) (e' : E) (he' : e' ∈ M) (hu : (e', true) ∉ h) :
    T M (h ++ [(e', true)]) = T M h - 1 := by
  unfold T
  rw [← Finset.add_sum_erase M _ he', ← Finset.add_sum_erase M _ he']
  have : ∑ x ∈ M.erase e', (if (x, true) ∈ h ++ [(e', true)] then (0:ℝ) else 1) =
      ∑ x ∈ M.erase e', (if (x, true) ∈ h then (0:ℝ) else 1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x ≠ e' := Finset.ne_of_mem_erase hx
    simp [List.mem_append, hx']
  rw [this]
  simp [List.mem_append, hu]

theorem sum_ind (M : Finset E) (h : List (E × Bool)) :
    ∑ e : E, (if e ∈ M ∧ (e, true) ∉ h then (1:ℝ) else 0) = T M h := by
  unfold T
  have : ∀ e, (if (e, true) ∈ h then (0:ℝ) else 1) = if (e, true) ∉ h then 1 else 0 := by
    intro e; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun e _ => this e), Finset.sum_boole, Finset.sum_boole]
  congr 2
  ext e; simp

theorem exists_mem_ends (e : E) : ∃ v, v ∈ G.ends e := by
  induction G.ends e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

theorem algValue_sm (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) :
    ∀ r (h : List (E × Bool)), (∀ p ∈ h, p.2 = true → p.1 ∈ M) →
      G.algValue (suggestedAlg M) r h =
        T M h * (1 - (1 - 1 / (Fintype.card E : ℝ)) ^ r) := by
  intro r
  induction r with
  | zero => intro h _; simp [TypeGraph.algValue]
  | succ r ih =>
    intro h hh
    have hm : (0 : ℝ) < Fintype.card E := by
      have := G.nonempty
      exact_mod_cast Fintype.card_pos
    set m : ℝ := (Fintype.card E : ℝ) with hmdef
    set c : ℝ := 1 - (1 - 1 / m) ^ r with hc
    have hstep : ∀ e : E, (if G.CanMatch h e then
          (suggestedAlg M).prob h e * (1 + G.algValue (suggestedAlg M) r (h ++ [(e, true)])) +
            (1 - (suggestedAlg M).prob h e) * G.algValue (suggestedAlg M) r (h ++ [(e, false)])
        else G.algValue (suggestedAlg M) r (h ++ [(e, false)])) =
        T M h * c + (if e ∈ M ∧ (e, true) ∉ h then (1:ℝ) else 0) * (1 - c) := by
      intro e
      have hrej : G.algValue (suggestedAlg M) r (h ++ [(e, false)]) = T M h * c := by
        rw [ih _ (by
          intro p hp hp2
          rcases List.mem_append.mp hp with hp | hp
          · exact hh p hp hp2
          · simp at hp; subst hp; simp at hp2), T_false]
      have hprob : (suggestedAlg M).prob h e = if e ∈ M then 1 else 0 := by
        simp [suggestedAlg, ruleAlg]
      by_cases heM : e ∈ M
      · by_cases hsel : (e, true) ∈ h
        · -- already selected: cannot match
          have hcm : ¬ G.CanMatch h e := by
            intro hcm
            obtain ⟨v, hv⟩ := exists_mem_ends G e
            exact hcm v hv ⟨(e, true), hsel, rfl, hv⟩
          rw [if_neg hcm, hrej]
          simp [heM, hsel]
        · have hcm : G.CanMatch h e := by
            intro v hv ⟨p, hp, hp2, hpv⟩
            have hp1 := hh p hp hp2
            by_cases hpe : p.1 = e
            · apply hsel
              have : p = (e, true) := Prod.ext hpe hp2
              rw [← this]; exact hp
            · exact hM p.1 hp1 e heM hpe v hpv hv
          rw [if_pos hcm, hprob, if_pos heM, hrej]
          rw [ih _ (by
            intro p hp hp2
            rcases List.mem_append.mp hp with hp | hp
            · exact hh p hp hp2
            · simp at hp; subst hp; exact heM), T_true M h e heM hsel]
          simp [heM, hsel]
          ring
      · have hsimp : (if e ∈ M ∧ (e, true) ∉ h then (1:ℝ) else 0) = 0 := by simp [heM]
        rw [hsimp, hprob, if_neg heM]
        split_ifs <;> simp [hrej]
    simp only [TypeGraph.algValue]
    rw [Finset.sum_congr rfl fun e _ => by rw [hstep e]]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [show (∑ x : E, (if x ∈ M ∧ (x, true) ∉ h then (1:ℝ) else 0) * (1 - c)) = T M h * (1 - c) by
      rw [← Finset.sum_mul, sum_ind]]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hmdef]
    have hcpow : (1 - (1 - 1 / m) ^ (r + 1)) = c + (1 - c) / m := by
      rw [hc, pow_succ]; field_simp; ring
    rw [hcpow]
    field_simp

theorem expAlg_sm (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) :
    G.expAlg (suggestedAlg M) = M.card * (1 - (1 - 1 / (G.m : ℝ)) ^ G.m) := by
  unfold TypeGraph.expAlg
  rw [algValue_sm G M hM G.m [] (by simp)]
  unfold T
  simp [TypeGraph.m]

theorem card_le_nu (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) :
    M.card ≤ G.nu := by
  unfold TypeGraph.nu
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)

theorem nu_le_card (M : Finset E) (hM : G.IsMaxMatching M) : G.nu ≤ M.card := by
  unfold TypeGraph.nu
  refine Finset.sup_le fun M' hM' => ?_
  have := hM.2 M' (Finset.mem_filter.mp hM').2
  simpa using this

theorem opt_le_nu {k : ℕ} (ω : Fin k → E) : G.opt ω ≤ G.nu := by
  unfold TypeGraph.opt
  refine Finset.sup_le fun M' hM' => ?_
  exact card_le_nu G M' (Finset.mem_filter.mp hM').2

theorem expOpt_le_nu : G.expOpt ≤ G.nu := by
  unfold TypeGraph.expOpt expect
  have hm : (0 : ℝ) < Fintype.card E := by
    have := G.nonempty
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (pow_pos hm _)]
  calc (∑ ω : Fin G.m → E, (G.opt ω : ℝ)) ≤ ∑ ω : Fin G.m → E, (G.nu : ℝ) :=
        Finset.sum_le_sum fun ω _ => by exact_mod_cast opt_le_nu G ω
    _ = G.nu * (Fintype.card E : ℝ) ^ G.m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        simp [TypeGraph.m]; ring

theorem pow_le_exp_neg_one (m : ℕ) (hm : 1 ≤ m) : (1 - 1 / (m : ℝ)) ^ m ≤ 1 / Real.exp 1 := by
  have h0 : 0 ≤ 1 - 1 / (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have h1 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (m : ℝ))); linarith
  calc (1 - 1 / (m : ℝ)) ^ m ≤ Real.exp (-(1 / (m : ℝ))) ^ m := pow_le_pow_left₀ h0 h1 m
    _ = 1 / Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        have h1m : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have : (m : ℝ) ≠ 0 := by linarith
        rw [show (m : ℝ) * -(1 / (m : ℝ)) = -1 by field_simp, Real.exp_neg, one_div]

theorem partA (M : Finset E) (hM : G.IsMaxMatching M) :
    (1 - 1 / Real.exp 1) * G.expOpt ≤ G.expAlg (suggestedAlg M) := by
  rw [expAlg_sm G M hM.1]
  have hm1 : 1 ≤ G.m := by
    have := G.nonempty
    exact Fintype.card_pos
  have hp := pow_le_exp_neg_one G.m hm1
  have hopt := expOpt_le_nu G
  have hnu : (G.nu : ℝ) ≤ M.card := by exact_mod_cast nu_le_card G M hM
  have he : 0 ≤ 1 - 1 / Real.exp 1 := by
    rw [sub_nonneg, div_le_one (Real.exp_pos 1)]
    exact Real.one_le_exp (by norm_num)
  calc (1 - 1 / Real.exp 1) * G.expOpt ≤ (1 - 1 / Real.exp 1) * M.card :=
        mul_le_mul_of_nonneg_left (hopt.trans hnu) he
    _ = M.card * (1 - 1 / Real.exp 1) := by ring
    _ ≤ M.card * (1 - (1 - 1 / (G.m : ℝ)) ^ G.m) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)


/-! ### Tightness: `n` bundles of `k` parallel edge types -/

def bundle (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    TypeGraph (ULift.{u} (Fin n × Bool)) (ULift.{u} (Fin n × Fin k)) where
  ends e := s(ULift.up (e.down.1, false), ULift.up (e.down.1, true))
  loopless e := by simp [Sym2.mk_isDiag_iff]
  nonempty := ⟨ULift.up (⟨0, hn⟩, ⟨0, hk⟩)⟩

section bundle
variable (n k : ℕ) (hn : 0 < n) (hk : 0 < k)

theorem mem_bundle_ends (e : ULift.{u} (Fin n × Fin k)) (v : ULift.{u} (Fin n × Bool)) :
    v ∈ (bundle.{u} n k hn hk).ends e ↔ v.down.1 = e.down.1 := by
  simp only [bundle, Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl) <;> rfl
  · intro h
    rcases v with ⟨⟨a, b⟩⟩
    simp only at h
    subst h
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem bundle_m : (bundle.{u} n k hn hk).m = n * k := by
  simp [TypeGraph.m]

theorem bundle_card_le (M : Finset (ULift.{u} (Fin n × Fin k)))
    (hM : EdmondsMatching65.Polyhedron.IsMatching (bundle.{u} n k hn hk).toGraph M) : M.card ≤ n := by
  have : M.card ≤ (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_card_of_injOn (fun e => e.down.1) (fun _ _ => Finset.mem_univ _) ?_
    intro e he f hf hef
    by_contra hne
    have h1 := (mem_bundle_ends n k hn hk e (ULift.up (e.down.1, false))).mpr rfl
    have h2 := (mem_bundle_ends n k hn hk f (ULift.up (e.down.1, false))).mpr hef
    exact hM e he f hf hne _ h1 h2
  simpa using this

theorem bundle_nu_ge : n ≤ (bundle.{u} n k hn hk).nu := by
  set M0 : Finset (ULift.{u} (Fin n × Fin k)) :=
    Finset.univ.image (fun i : Fin n => ULift.up (i, ⟨0, hk⟩)) with hM0
  have hc : M0.card = n := by
    rw [hM0, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      simp only [ULift.up.injEq, Prod.mk.injEq] at hij
      exact hij.1
  have hm : EdmondsMatching65.Polyhedron.IsMatching (bundle.{u} n k hn hk).toGraph M0 := by
    intro e he f hf hne v hv hv'
    rw [hM0, Finset.mem_image] at he hf
    obtain ⟨i, _, rfl⟩ := he
    obtain ⟨j, _, rfl⟩ := hf
    have h1 := (mem_bundle_ends n k hn hk _ v).mp hv
    have h2 := (mem_bundle_ends n k hn hk _ v).mp hv'
    apply hne
    simp only at h1 h2
    rw [← h1, ← h2]
  have := card_le_nu _ M0 hm
  omega

/-- bundles present in the arrival sequence -/
def present {m : ℕ} (ω : Fin m → ULift.{u} (Fin n × Fin k)) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ t, (ω t).down.1 = i

theorem present_le_opt {m : ℕ} (ω : Fin m → ULift.{u} (Fin n × Fin k)) :
    (present n k ω).card ≤ (bundle.{u} n k hn hk).opt ω := by
  set Mω := (Finset.univ.image ω).filter
    (fun e => ∀ t, (ω t).down.1 = e.down.1 → e.down.2 ≤ (ω t).down.2) with hMω
  have hsub : Mω ⊆ Finset.univ.image ω := Finset.filter_subset _ _
  have hm : EdmondsMatching65.Polyhedron.IsMatching (bundle.{u} n k hn hk).toGraph Mω := by
    intro e he f hf hne v hv hv'
    have h1 := (mem_bundle_ends n k hn hk _ v).mp hv
    have h2 := (mem_bundle_ends n k hn hk _ v).mp hv'
    have hef : e.down.1 = f.down.1 := h1.symm.trans h2
    rw [hMω, Finset.mem_filter, Finset.mem_image] at he hf
    obtain ⟨⟨t1, _, ht1⟩, he2⟩ := he
    obtain ⟨⟨t2, _, ht2⟩, hf2⟩ := hf
    have a1 := he2 t2 (by rw [ht2]; exact hef.symm)
    have a2 := hf2 t1 (by rw [ht1]; exact hef)
    rw [ht2] at a1; rw [ht1] at a2
    apply hne
    rcases e with ⟨⟨e1, e2⟩⟩; rcases f with ⟨⟨f1, f2⟩⟩
    simp only at hef a1 a2
    rw [hef, le_antisymm a1 a2]
  have hcard : (present n k ω).card ≤ Mω.card := by
    refine le_trans (Finset.card_le_card (t := Mω.image (fun e => e.down.1)) ?_) Finset.card_image_le
    intro i hi
    simp only [present, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨t0, ht0⟩ := hi
    have hne : (Finset.univ.filter fun t => (ω t).down.1 = i).Nonempty := ⟨t0, by simp [ht0]⟩
    obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image _ (fun t => (ω t).down.2) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Finset.mem_image]
    refine ⟨ω t, ?_, ht⟩
    rw [hMω, Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun t' ht' => ?_⟩
    exact hmin t' (by simp [ht', ht])
  have hle : Mω.card ≤ (bundle.{u} n k hn hk).opt ω := by
    unfold TypeGraph.opt
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by convert hsub), hm⟩)
  exact hcard.trans hle

theorem card_avoid (m : ℕ) (i : Fin n) :
    (Finset.univ.filter fun ω : Fin m → ULift.{u} (Fin n × Fin k) => ∀ t, (ω t).down.1 ≠ i).card
      = ((n - 1) * k) ^ m := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ (e : ULift.{u} (Fin n × Fin k)) => e.down.1 ≠ i))]
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.card_congr (Equiv.subtypeEquiv (Equiv.ulift) (fun _ => Iff.rfl)
    : {e : ULift.{u} (Fin n × Fin k) // e.down.1 ≠ i} ≃ {x : Fin n × Fin k // x.1 ≠ i})]
  rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a : Fin n => a ≠ i))]
  rw [Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem bundle_expOpt_ge :
    (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ (n * k)) ≤ (bundle.{u} n k hn hk).expOpt := by
  unfold TypeGraph.expOpt expect
  rw [bundle_m]
  have hcardE : Fintype.card (ULift.{u} (Fin n × Fin k)) = n * k := by simp
  rw [hcardE]
  set m := n * k with hmdef
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := Nat.mul_pos hn hk
    exact_mod_cast this
  rw [le_div_iff₀ (pow_pos hmpos _)]
  have hsum : (∑ ω : Fin m → ULift.{u} (Fin n × Fin k), ((present n k ω).card : ℝ)) =
      n * ((m : ℝ) ^ m - (((n - 1) * k : ℕ) : ℝ) ^ m) := by
    have h1 : ∀ ω : Fin m → ULift.{u} (Fin n × Fin k), ((present n k ω).card : ℝ) =
        ∑ i : Fin n, (1 - if (∀ t, (ω t).down.1 ≠ i) then (1:ℝ) else 0) := by
      intro ω
      rw [present, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : ∃ t, (ω t).down.1 = i
      · have h' : ¬ ∀ t, (ω t).down.1 ≠ i := by push Not; exact h
        simp [h, h']
      · have h' : ∀ t, (ω t).down.1 ≠ i := by push Not at h; exact h
        simp [h, h']
    rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_comm]
    have h2 : ∀ i : Fin n, (∑ ω : Fin m → ULift.{u} (Fin n × Fin k),
        (1 - if (∀ t, (ω t).down.1 ≠ i) then (1:ℝ) else 0)) = (m : ℝ) ^ m - (((n - 1) * k : ℕ) : ℝ) ^ m := by
      intro i
      rw [Finset.sum_sub_distrib, Finset.sum_boole, card_avoid n k m i]
      simp [Finset.card_univ, Fintype.card_fun, hcardE]
    rw [Finset.sum_congr rfl fun i _ => h2 i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle : (∑ ω : Fin m → ULift.{u} (Fin n × Fin k), ((present n k ω).card : ℝ)) ≤
      ∑ ω : Fin m → ULift.{u} (Fin n × Fin k), ((bundle.{u} n k hn hk).opt ω : ℝ) :=
    Finset.sum_le_sum fun ω _ => by exact_mod_cast present_le_opt n k hn hk ω
  refine le_trans (le_of_eq ?_) (hsum ▸ hle)
  have hn1 : 1 ≤ n := hn
  have hcast : (((n - 1) * k : ℕ) : ℝ) = (1 - 1 / (n : ℝ)) * m := by
    rw [hmdef]; push_cast [Nat.cast_sub hn1]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hcast, mul_pow]
  ring

end bundle

theorem exp_neg_one_le_pow (m : ℕ) (hm : 1 ≤ m) :
    1 / Real.exp 1 - 1 / (m : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this
    have h := (div_le_one (Real.exp_pos 1)).mpr (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1))
    simp only [Nat.cast_one, div_one, sub_self, pow_one]
    linarith
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h
    set a : ℝ := (m : ℝ) - 1 with ha
    have hapos : 0 < a := by linarith
    -- 1 - 1/m ≥ exp(-1/a)
    have hkey : Real.exp (-(1 / a)) ≤ 1 - 1 / (m : ℝ) := by
      have h1 : 1 + 1 / a ≤ Real.exp (1 / a) := by
        have := Real.add_one_le_exp (1 / a); linarith
      rw [Real.exp_neg]
      have hpos : 0 < 1 + 1 / a := by positivity
      calc (Real.exp (1 / a))⁻¹ ≤ (1 + 1 / a)⁻¹ := inv_anti₀ hpos h1
        _ = 1 - 1 / (m : ℝ) := by
          have hm0 : (m : ℝ) ≠ 0 := by linarith
          have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
          rw [ha, show (1 : ℝ) + 1 / ((m : ℝ) - 1) = (m : ℝ) / ((m : ℝ) - 1) by field_simp; ring,
            inv_div]
          field_simp
    have hpow : Real.exp (-1) ≤ (1 - 1 / (m : ℝ)) ^ (m - 1) := by
      have := pow_le_pow_left₀ (Real.exp_pos _).le hkey (m - 1)
      rw [← Real.exp_nat_mul] at this
      have hc : ((m - 1 : ℕ) : ℝ) = a := by rw [ha]; push_cast [Nat.cast_sub hm]; ring
      rw [hc, show a * -(1 / a) = -1 by field_simp] at this
      exact this
    have h0 : 0 ≤ 1 - 1 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hm'
    calc 1 / Real.exp 1 - 1 / (m : ℝ) ≤ Real.exp (-1) * (1 - 1 / (m : ℝ)) := by
          rw [Real.exp_neg, ← one_div]
          have : 1 / Real.exp 1 ≤ 1 := by
            rw [div_le_one (Real.exp_pos 1)]; exact Real.one_le_exp (by norm_num)
          have : 0 ≤ 1 / (m : ℝ) := by positivity
          nlinarith
      _ ≤ (1 - 1 / (m : ℝ)) ^ (m - 1) * (1 - 1 / (m : ℝ)) := mul_le_mul_of_nonneg_right hpow h0
      _ = (1 - 1 / (m : ℝ)) ^ m := by rw [← pow_succ]; congr 1; omega

theorem partB (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∃ (V E : Type u) (_ : Fintype V) (_ : Fintype E) (G : TypeGraph V E), N ≤ G.nu ∧
      ∀ M : Finset E, G.IsMaxMatching M →
        G.expAlg (suggestedAlg M) ≤ (1 - 1 / Real.exp 1 + δ) * G.expOpt := by
  set n := N + 1 with hndef
  set k := ⌈(2 + δ) / δ⌉₊ + 1 with hkdef
  have hn : 0 < n := Nat.succ_pos _
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨ULift.{u} (Fin n × Bool), ULift.{u} (Fin n × Fin k), inferInstance, inferInstance,
    bundle.{u} n k hn hk, ?_, ?_⟩
  · exact (Nat.le_succ N).trans (bundle_nu_ge n k hn hk)
  · intro M hM
    rw [expAlg_sm _ M hM.1, bundle_m]
    have hMn : (M.card : ℝ) ≤ n := by exact_mod_cast bundle_card_le n k hn hk M hM.1
    have hopt := bundle_expOpt_ge n k hn hk
    set m := n * k with hmdef
    have hm1 : 1 ≤ m := Nat.mul_pos hn hk
    have hkm : (k : ℝ) ≤ m := by
      have : k ≤ m := Nat.le_mul_of_pos_left k hn
      exact_mod_cast this
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk_ge : (2 + δ) / δ ≤ k := by
      have := Nat.le_ceil ((2 + δ) / δ)
      rw [hkdef]; push_cast; linarith
    -- (1 - 1/n)^m ≤ 1/k
    have hr : (1 - 1 / (n : ℝ)) ^ m ≤ 1 / (k : ℝ) := by
      have h1 := pow_le_exp_neg_one n hn
      have h0 : 0 ≤ (1 - 1 / (n : ℝ)) ^ n := by
        apply pow_nonneg; rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]
        exact_mod_cast hn
      have h2 : (1 - 1 / (n : ℝ)) ^ m = ((1 - 1 / (n : ℝ)) ^ n) ^ k := by rw [← pow_mul]
      rw [h2]
      calc ((1 - 1 / (n : ℝ)) ^ n) ^ k ≤ (1 / Real.exp 1) ^ k := pow_le_pow_left₀ h0 h1 k
        _ = 1 / Real.exp k := by rw [one_div_pow, ← Real.exp_nat_mul, mul_one]
        _ ≤ 1 / (k : ℝ) := by
          apply one_div_le_one_div_of_le hkpos
          have := Real.add_one_le_exp (k : ℝ); linarith
    have hq := exp_neg_one_le_pow m hm1
    have hmk : 1 / (m : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hkpos hkm
    have hdk : (2 + δ) / (k : ℝ) ≤ δ := by
      rw [div_le_iff₀ hkpos]
      rw [div_le_iff₀ hδ] at hk_ge
      linarith
    have he1 : 1 / Real.exp 1 ≤ 1 := by
      rw [div_le_one (Real.exp_pos 1)]; exact Real.one_le_exp (by norm_num)
    have he0 : 0 < 1 / Real.exp 1 := by positivity
    set a := 1 - 1 / Real.exp 1 with ha
    have hq' : 1 - (1 - 1 / (m : ℝ)) ^ m ≤ a + 1 / (k : ℝ) := by linarith
    have hq0 : 0 ≤ 1 - (1 - 1 / (m : ℝ)) ^ m := by
      have := pow_le_exp_neg_one m hm1; linarith
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hinv : 1 / (k : ℝ) * (2 + δ) ≤ δ := by rw [one_div_mul_eq_div]; exact hdk
    have hk1 : 0 ≤ 1 / (k : ℝ) := by positivity
    calc (M.card : ℝ) * (1 - (1 - 1 / (m : ℝ)) ^ m)
        ≤ n * (a + 1 / (k : ℝ)) := mul_le_mul hMn hq' hq0 hnpos.le
      _ ≤ (a + δ) * (n * (1 - 1 / (k : ℝ))) := by
          have : a + 1 / (k : ℝ) ≤ (a + δ) * (1 - 1 / (k : ℝ)) := by nlinarith
          nlinarith
      _ ≤ (a + δ) * (n * (1 - (1 - 1 / (n : ℝ)) ^ m)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply mul_le_mul_of_nonneg_left _ hnpos.le
          linarith
      _ ≤ (a + δ) * (bundle.{u} n k hn hk).expOpt := mul_le_mul_of_nonneg_left hopt (by linarith)

end SMCalc

end KIIDEdgeMatch

open KIIDEdgeMatch

theorem solution :
    (∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E) (M : Finset E),
        G.IsMaxMatching M → (1 - 1 / Real.exp 1) * G.expOpt ≤ G.expAlg (suggestedAlg M)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ N : ℕ,
      ∃ (V E : Type u) (_ : Fintype V) (_ : Fintype E) (G : TypeGraph V E), N ≤ G.nu ∧
        ∀ M : Finset E, G.IsMaxMatching M →
          G.expAlg (suggestedAlg M) ≤ (1 - 1 / Real.exp 1 + δ) * G.expOpt) :=
  ⟨fun V E _ _ G M hM => SMCalc.partA G M hM, fun δ hδ N => SMCalc.partB δ hδ N⟩
