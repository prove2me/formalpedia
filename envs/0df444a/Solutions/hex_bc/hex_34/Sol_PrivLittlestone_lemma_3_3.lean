-- Prove2me | solution 1 for PrivLittlestone.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:04:10.391852+00:00
-- url     : https://prove2.me/submissions/9d861f96-b379-4725-a574-42cb7686328f

import Mathlib
import Definitions.hex_69.hex_98.Def_PrivLittlestone_gibbsExp
import Definitions.hex_6d.hex_86.Def_PrivLittlestone_gammaTerm

namespace PL33Aux

open PrivLittlestone

open Classical in
theorem l31 {Z U : Type*} {D : ℕ} {B : ℝ} (sys : RankedCandidateSystem Z U D B)
    (η a : ℝ) (hη : 0 < η) (S : List Z) (u : Z) :
    (∑ g ∈ sys.C (S ++ [u]) \ sys.C S, weight sys η a (S ++ [u]) g) ≤
        gammaTerm η a B D * potential sys η a S ∧
      potential sys η a (S ++ [u]) ≤ (1 + gammaTerm η a B D) * potential sys η a S := by
  have hN : IsInsDelNeighbor (S ++ [u]) S := Or.inr ⟨S, [], u, by simp, rfl⟩
  have wpos : ∀ (T : List Z) (h : U), 0 ≤ weight sys η a T h := fun T h => (Real.exp_pos _).le
  have hB1 := sys.one_le_B
  have hx0 : 0 < B * Real.exp (-a) := mul_pos (by linarith) (Real.exp_pos _)
  have key : ∀ g ∈ sys.C (S ++ [u]), g ∉ sys.C S →
      weight sys η a (S ++ [u]) g ≤
        Real.exp η * Real.exp (-a * ((sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g : ℕ) : ℝ)) *
          weight sys η a S (sys.F (S ++ [u]) S g) := by
    intro g hg hgn
    have hl : |((cumLoss sys (S ++ [u]) g : ℕ) : ℝ) -
        ((cumLoss sys S (sys.F (S ++ [u]) S g) : ℕ) : ℝ)| ≤ 1 := sys.F_loss _ _ hN g hg
    have hr := sys.F_rank _ _ hN g hg hgn
    unfold weight
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hr.le]
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hη.le
    linarith
  have P1 : (∑ g ∈ sys.C (S ++ [u]) \ sys.C S, weight sys η a (S ++ [u]) g) ≤
      gammaTerm η a B D * potential sys η a S := by
    have hmaps : ∀ g ∈ sys.C (S ++ [u]) \ sys.C S,
        ((sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) : U × ℕ) ∈
          sys.C S ×ˢ Finset.Icc 1 D := by
      intro g hg
      rw [Finset.mem_sdiff] at hg
      have hr := sys.F_rank _ _ hN g hg.1 hg.2
      have hD := sys.ρ_le (sys.F (S ++ [u]) S g)
      rw [Finset.mem_product, Finset.mem_Icc]
      exact ⟨sys.F_mem _ _ hN g hg.1, by omega, by omega⟩
    calc (∑ g ∈ sys.C (S ++ [u]) \ sys.C S, weight sys η a (S ++ [u]) g)
        ≤ ∑ g ∈ sys.C (S ++ [u]) \ sys.C S,
            (fun p : U × ℕ => Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S p.1)
              (sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) := by
          apply Finset.sum_le_sum
          intro g hg
          rw [Finset.mem_sdiff] at hg
          exact key g hg.1 hg.2
      _ = ∑ p ∈ sys.C S ×ˢ Finset.Icc 1 D,
            ∑ g ∈ (sys.C (S ++ [u]) \ sys.C S).filter (fun g =>
              ((sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) : U × ℕ) = p),
            (fun p : U × ℕ => Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S p.1)
              (sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ p ∈ sys.C S ×ˢ Finset.Icc 1 D,
            B ^ p.2 * (Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S p.1) := by
          apply Finset.sum_le_sum
          rintro ⟨h, j⟩ hp
          rw [Finset.mem_product, Finset.mem_Icc] at hp
          have e1 : ∀ g ∈ (sys.C (S ++ [u]) \ sys.C S).filter (fun g =>
              ((sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) : U × ℕ) = (h, j)),
              (fun p : U × ℕ => Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S p.1)
                (sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) =
              Real.exp η * Real.exp (-a * (j : ℝ)) * weight sys η a S h := by
            intro g hg
            rw [(Finset.mem_filter.mp hg).2]
          rw [Finset.sum_congr rfl e1, Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (wpos _ _))
          refine le_trans ?_ (sys.F_fiber _ _ hN h hp.1 j hp.2.1)
          have hsub : (sys.C (S ++ [u]) \ sys.C S).filter (fun g =>
              ((sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) : U × ℕ) = (h, j)) ⊆
              (sys.C (S ++ [u])).filter
                (fun g => sys.F (S ++ [u]) S g = h ∧ sys.ρ h - sys.ρ g = j) := by
            intro g hg
            rw [Finset.mem_filter, Finset.mem_sdiff, Prod.mk.injEq] at hg
            rw [Finset.mem_filter]
            obtain ⟨⟨hg1, _⟩, hF, hj⟩ := hg
            subst hF
            exact ⟨hg1, rfl, hj⟩
          exact_mod_cast Finset.card_le_card hsub
      _ = gammaTerm η a B D * potential sys η a S := by
          unfold gammaTerm potential
          rw [Finset.sum_product, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
  refine ⟨P1, ?_⟩
  have hsplit : (∑ g ∈ sys.C (S ++ [u]) \ sys.C S, weight sys η a (S ++ [u]) g) +
      ∑ g ∈ sys.C (S ++ [u]) ∩ sys.C S, weight sys η a (S ++ [u]) g =
      ∑ g ∈ sys.C (S ++ [u]), weight sys η a (S ++ [u]) g := by
    have h := Finset.sum_sdiff (f := fun g => weight sys η a (S ++ [u]) g)
      (Finset.inter_subset_left (s₁ := sys.C (S ++ [u])) (s₂ := sys.C S))
    rwa [Finset.sdiff_inter_self_left] at h
  have hcom : (∑ g ∈ sys.C (S ++ [u]) ∩ sys.C S, weight sys η a (S ++ [u]) g) ≤
      potential sys η a S := by
    calc (∑ g ∈ sys.C (S ++ [u]) ∩ sys.C S, weight sys η a (S ++ [u]) g)
        ≤ ∑ g ∈ sys.C (S ++ [u]) ∩ sys.C S, weight sys η a S g := by
          apply Finset.sum_le_sum
          intro g _
          have hc : ((cumLoss sys (S ++ [u]) g : ℕ) : ℝ) =
              (cumLoss sys S g : ℝ) + (sys.loss u g : ℝ) := by
            simp [cumLoss]
          unfold weight
          rw [Real.exp_le_exp, hc]
          have := mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (sys.loss u g))
          linarith
      _ ≤ ∑ g ∈ sys.C S, weight sys η a S g :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun g _ _ => wpos _ _)
  have hpot : potential sys η a (S ++ [u]) =
      ∑ g ∈ sys.C (S ++ [u]), weight sys η a (S ++ [u]) g := rfl
  rw [hpot, ← hsplit]
  linarith

theorem l32 {Z U : Type*} {D : ℕ} {B : ℝ} (sys : RankedCandidateSystem Z U D B)
    (η a : ℝ) (hη : 0 < η) (ha : 0 < a) (S₀ us : List Z) :
    potential sys η a (S₀ ++ us) / potential sys η a S₀ ≤
      gibbsExp sys η a S₀ (fun h => Real.exp (-η * (us.map fun u => (sys.loss u h : ℝ)).sum)) +
        (1 + gammaTerm η a B D) ^ us.length - 1 := by
  classical
  obtain ⟨γ, hγe⟩ : ∃ γ : ℝ, gammaTerm η a B D = γ := ⟨_, rfl⟩
  have hB1 := sys.one_le_B
  have hγ0 : 0 ≤ γ := by
    rw [← hγe]
    unfold gammaTerm
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ =>
      mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
  have wpos : ∀ (T : List Z) (h : U), 0 ≤ weight sys η a T h := fun T h => (Real.exp_pos _).le
  have hcast : ∀ (h : U) (vs : List Z), (((vs.map fun u => sys.loss u h).sum : ℕ) : ℝ) =
      (vs.map fun u => (sys.loss u h : ℝ)).sum := by
    intro h vs
    induction vs with
    | nil => simp
    | cons v vs ih => simp [ih]
  have wapp : ∀ (S vs : List Z) (h : U), weight sys η a (S ++ vs) h =
      weight sys η a S h * Real.exp (-η * (vs.map fun u => (sys.loss u h : ℝ)).sum) := by
    intro S vs h
    unfold weight cumLoss
    rw [← Real.exp_add, List.map_append, List.sum_append, Nat.cast_add, hcast h vs]
    congr 1
    ring
  have wmono : ∀ (S : List Z) (u : Z) (h : U),
      weight sys η a (S ++ [u]) h ≤ weight sys η a S h := by
    intro S u h
    rw [wapp]
    have : Real.exp (-η * ([u].map fun u => (sys.loss u h : ℝ)).sum) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) (sys.loss u h)]
    nlinarith [wpos S h]
  have hZ0 : 0 < potential sys η a S₀ :=
    Finset.sum_pos (fun h _ => Real.exp_pos _) (sys.C_nonempty S₀)
  have inv : ∀ vs : List Z,
      (∑ h ∈ sys.C (S₀ ++ vs) \ sys.C S₀, weight sys η a (S₀ ++ vs) h) ≤
        ((1 + γ) ^ vs.length - 1) * potential sys η a S₀ ∧
      potential sys η a (S₀ ++ vs) ≤ (1 + γ) ^ vs.length * potential sys η a S₀ := by
    intro vs
    induction vs using List.reverseRecOn with
    | nil => simp
    | append_singleton vs u ih =>
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨k1, k2⟩ := l31 sys η a hη (S₀ ++ vs) u
      rw [hγe] at k1 k2
      rw [← List.append_assoc, List.length_append, List.length_singleton, pow_succ]
      have hpz : 0 ≤ (1 + γ) ^ vs.length * potential sys η a S₀ :=
        mul_nonneg (pow_nonneg (by linarith) _) hZ0.le
      constructor
      · rw [← Finset.sum_filter_add_sum_filter_not (sys.C (S₀ ++ vs ++ [u]) \ sys.C S₀)
          (fun h => h ∈ sys.C (S₀ ++ vs))]
        have e1 : (∑ h ∈ (sys.C (S₀ ++ vs ++ [u]) \ sys.C S₀).filter
            (fun h => h ∈ sys.C (S₀ ++ vs)), weight sys η a (S₀ ++ vs ++ [u]) h) ≤
            ∑ h ∈ sys.C (S₀ ++ vs) \ sys.C S₀, weight sys η a (S₀ ++ vs) h := by
          refine (Finset.sum_le_sum fun h _ => wmono _ u h).trans ?_
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => wpos _ _)
          intro h hh
          rw [Finset.mem_filter, Finset.mem_sdiff] at hh
          rw [Finset.mem_sdiff]
          exact ⟨hh.2, hh.1.2⟩
        have e2 : (∑ h ∈ (sys.C (S₀ ++ vs ++ [u]) \ sys.C S₀).filter
            (fun h => ¬ h ∈ sys.C (S₀ ++ vs)), weight sys η a (S₀ ++ vs ++ [u]) h) ≤
            ∑ h ∈ sys.C (S₀ ++ vs ++ [u]) \ sys.C (S₀ ++ vs),
              weight sys η a (S₀ ++ vs ++ [u]) h := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => wpos _ _)
          intro h hh
          rw [Finset.mem_filter, Finset.mem_sdiff] at hh
          rw [Finset.mem_sdiff]
          exact ⟨hh.1.1, hh.2⟩
        have e3 := mul_le_mul_of_nonneg_left ih2 hγ0
        nlinarith
      · have := mul_le_mul_of_nonneg_left ih2 (show 0 ≤ 1 + γ by linarith)
        nlinarith
  obtain ⟨i1, _⟩ := inv us
  have hold : (∑ h ∈ (sys.C (S₀ ++ us)).filter (fun h => h ∈ sys.C S₀),
      weight sys η a (S₀ ++ us) h) ≤ potential sys η a S₀ *
        gibbsExp sys η a S₀ (fun h => Real.exp (-η * (us.map fun u => (sys.loss u h : ℝ)).sum)) := by
    have e : potential sys η a S₀ *
        gibbsExp sys η a S₀ (fun h => Real.exp (-η * (us.map fun u => (sys.loss u h : ℝ)).sum)) =
        ∑ h ∈ sys.C S₀, weight sys η a (S₀ ++ us) h := by
      unfold gibbsExp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [wapp, gibbs, if_pos hh]
      field_simp
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => wpos _ _)
    intro h hh
    exact (Finset.mem_filter.mp hh).2
  have hnew : (∑ h ∈ (sys.C (S₀ ++ us)).filter (fun h => ¬ h ∈ sys.C S₀),
      weight sys η a (S₀ ++ us) h) ≤
      ∑ h ∈ sys.C (S₀ ++ us) \ sys.C S₀, weight sys η a (S₀ ++ us) h := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => wpos _ _)
    intro h hh
    rw [Finset.mem_filter] at hh
    rw [Finset.mem_sdiff]
    exact hh
  have hsplit := Finset.sum_filter_add_sum_filter_not (sys.C (S₀ ++ us))
    (fun h => h ∈ sys.C S₀) (fun h => weight sys η a (S₀ ++ us) h)
  have hpot : potential sys η a (S₀ ++ us) =
      ∑ h ∈ sys.C (S₀ ++ us), weight sys η a (S₀ ++ us) h := rfl
  rw [div_le_iff₀ hZ0, hγe, hpot, ← hsplit]
  linarith

end PL33Aux

open PrivLittlestone

theorem solution {Z U : Type*} {D : ℕ} {B : ℝ} (sys : RankedCandidateSystem Z U D B)
    (η a : ℝ) (hη : 0 < η) (ha : 0 < a) (T : ℕ) (S A : List Z) (hb : A.length ≤ T)
    (hA : ∀ u ∈ A, (1 : ℝ) / 3 ≤ gibbsExp sys η a S (fun h => (sys.loss u h : ℝ)))
    (hηb : 12 ≤ η * (A.length : ℝ)) (hγ : gammaTerm η a B D * (T : ℝ) ≤ 1 / 200) :
    potential sys η a (S ++ A) ≤ 9 / 10 * potential sys η a S := by
  have h32 := PL33Aux.l32 sys η a hη ha S A
  obtain ⟨γ, hγe⟩ : ∃ γ : ℝ, gammaTerm η a B D = γ := ⟨_, rfl⟩
  rw [hγe] at h32 hγ
  have hB1 := sys.one_le_B
  have hγ0 : 0 ≤ γ := by
    rw [← hγe]
    unfold gammaTerm
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ =>
      mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
  have hZ0 : 0 < potential sys η a S :=
    Finset.sum_pos (fun h _ => Real.exp_pos _) (sys.C_nonempty S)
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = (A.length : ℝ) := ⟨_, rfl⟩
  rw [← hb_def] at hηb
  have hbT : b ≤ (T : ℝ) := by rw [hb_def]; exact_mod_cast hb
  have hb0 : 0 < b := by
    by_contra h
    push_neg at h
    nlinarith
  -- the Gibbs weights
  have hq0 : ∀ h, 0 ≤ gibbs sys η a S h := by
    intro h
    unfold gibbs
    split_ifs
    · exact div_nonneg (Real.exp_pos _).le hZ0.le
    · exact le_refl _
  have hq1 : ∑ h ∈ sys.C S, gibbs sys η a S h = 1 := by
    have e : ∀ h ∈ sys.C S, gibbs sys η a S h = weight sys η a S h / potential sys η a S :=
      fun h hh => by rw [gibbs, if_pos hh]
    rw [Finset.sum_congr rfl e, ← Finset.sum_div]
    exact div_self hZ0.ne'
  have hLb : ∀ (h : U) (A' : List Z), 0 ≤ (A'.map fun u => (sys.loss u h : ℝ)).sum ∧
      (A'.map fun u => (sys.loss u h : ℝ)).sum ≤ (A'.length : ℝ) := by
    intro h A'
    induction A' with
    | nil => simp
    | cons u A' ih =>
      have h1 : ((sys.loss u h : ℕ) : ℝ) ≤ 1 := by exact_mod_cast sys.loss_le_one u h
      have h0 : (0 : ℝ) ≤ (sys.loss u h : ℕ) := Nat.cast_nonneg _
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      constructor <;> linarith [ih.1, ih.2]
  have hEL : ∀ A' : List Z,
      (∀ u ∈ A', (1 : ℝ) / 3 ≤ gibbsExp sys η a S (fun h => (sys.loss u h : ℝ))) →
      (A'.length : ℝ) / 3 ≤
        ∑ h ∈ sys.C S, gibbs sys η a S h * (A'.map fun u => (sys.loss u h : ℝ)).sum := by
    intro A'
    induction A' with
    | nil => intro _; simp
    | cons u A' ih =>
      intro hyp
      have h1 := hyp u List.mem_cons_self
      have h2 := ih (fun v hv => hyp v (List.mem_cons_of_mem _ hv))
      unfold gibbsExp at h1
      simp only [List.map_cons, List.sum_cons, List.length_cons, mul_add, Finset.sum_add_distrib]
      push_cast
      linarith
  have hEL' := hEL A hA
  rw [← hb_def] at hEL'
  -- exp(-η b) ≤ 1/13
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-η * b) := ⟨_, rfl⟩
  have hE13 : E ≤ 1 / 13 := by
    have h13 : (13 : ℝ) ≤ Real.exp 12 := by
      have := Real.add_one_le_exp (12 : ℝ)
      linarith
    have h1 : E ≤ Real.exp (-12) := by
      rw [hE, Real.exp_le_exp]
      linarith
    have h2 : Real.exp (-12) ≤ 1 / 13 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h13
    linarith
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  -- chord bound
  have chord : ∀ h, Real.exp (-η * (A.map fun u => (sys.loss u h : ℝ)).sum) ≤
      1 - (A.map fun u => (sys.loss u h : ℝ)).sum / b * (1 - E) := by
    intro h
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (A.map fun u => (sys.loss u h : ℝ)).sum := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by rw [hL]; exact (hLb h A).1
    have hL1 : L ≤ b := by rw [hL, hb_def]; exact (hLb h A).2
    rw [← hL]
    have ht0 : 0 ≤ L / b := div_nonneg hL0 hb0.le
    have ht1 : 0 ≤ 1 - L / b := by
      rw [sub_nonneg, div_le_one hb0]
      exact hL1
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-η * b)) ht1 ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    have ht : L / b * (-η * b) = -η * L := by
      field_simp
    rw [ht, ← hE] at hc
    linarith
  have hG : gibbsExp sys η a S
      (fun h => Real.exp (-η * (A.map fun u => (sys.loss u h : ℝ)).sum)) ≤ 1 - (1 - E) / 3 := by
    have hG1 : gibbsExp sys η a S
        (fun h => Real.exp (-η * (A.map fun u => (sys.loss u h : ℝ)).sum)) ≤
        ∑ h ∈ sys.C S, gibbs sys η a S h *
          (1 - (A.map fun u => (sys.loss u h : ℝ)).sum / b * (1 - E)) := by
      unfold gibbsExp
      exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (chord h) (hq0 h)
    have hG2 : ∑ h ∈ sys.C S, gibbs sys η a S h *
          (1 - (A.map fun u => (sys.loss u h : ℝ)).sum / b * (1 - E)) =
        1 - (1 - E) / b *
          ∑ h ∈ sys.C S, gibbs sys η a S h * (A.map fun u => (sys.loss u h : ℝ)).sum := by
      have e : ∀ h ∈ sys.C S, gibbs sys η a S h *
          (1 - (A.map fun u => (sys.loss u h : ℝ)).sum / b * (1 - E)) =
          gibbs sys η a S h - (1 - E) / b *
            (gibbs sys η a S h * (A.map fun u => (sys.loss u h : ℝ)).sum) := by
        intro h _
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, hq1]
    have hG3 : (1 - E) / b * (b / 3) ≤ (1 - E) / b *
        ∑ h ∈ sys.C S, gibbs sys η a S h * (A.map fun u => (sys.loss u h : ℝ)).sum :=
      mul_le_mul_of_nonneg_left hEL' (div_nonneg (by linarith) hb0.le)
    have hG4 : (1 - E) / b * (b / 3) = (1 - E) / 3 := by
      field_simp
    linarith
  have hp : (1 + γ) ^ A.length ≤ 200 / 199 := by
    have h1 : (1 + γ) ^ A.length ≤ Real.exp γ ^ A.length :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp γ]) _
    rw [← Real.exp_nat_mul, ← hb_def] at h1
    have h2 : b * γ ≤ 1 / 200 := by
      have := mul_le_mul_of_nonneg_left hbT hγ0
      linarith
    have h3 : Real.exp (b * γ) ≤ Real.exp (1 / 200) := Real.exp_le_exp.mpr h2
    have h4 : Real.exp (1 / 200) ≤ 200 / 199 := by
      have h := Real.add_one_le_exp (-(1 / 200 : ℝ))
      have e : Real.exp (1 / 200) = (Real.exp (-(1 / 200 : ℝ)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [e]
      calc (Real.exp (-(1 / 200 : ℝ)))⁻¹ ≤ ((199 : ℝ) / 200)⁻¹ :=
            inv_anti₀ (by norm_num) (by linarith)
        _ = 200 / 199 := by norm_num
    linarith
  rw [div_le_iff₀ hZ0] at h32
  refine h32.trans (mul_le_mul_of_nonneg_right ?_ hZ0.le)
  linarith
