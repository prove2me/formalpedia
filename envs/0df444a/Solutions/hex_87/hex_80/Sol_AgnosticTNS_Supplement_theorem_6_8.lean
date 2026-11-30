-- Prove2me | solution 1 for AgnosticTNS.Supplement.theorem_6_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:22.804134+00:00
-- url     : https://prove2.me/submissions/75766e4b-5c65-4a78-9c68-ba3e953d8102

import Mathlib
import Definitions.hex_3c.hex_c0.Def_AgnosticTNS_Supplement_rerouteWeight
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi

open Classical
set_option linter.unusedVariables false

namespace AgnosticTNS.Supplement.RR

theorem transfer {n d : ℕ} {G1 G2 : SimpleGraph (Fin n)} {w1 : G1.edgeSet → ℕ} {w2 : G2.edgeSet → ℕ}
    (φ1 : (v : Fin n) → Fin d → ((e : G1.incidenceSet v) →
      Fin (w1 ⟨e.1, G1.incidenceSet_subset v e.2⟩)) → ℂ)
    (φ2 : (v : Fin n) → Fin d → ((e : G2.incidenceSet v) →
      Fin (w2 ⟨e.1, G2.incidenceSet_subset v e.2⟩)) → ℂ)
    (Φ : ((e : G2.edgeSet) → Fin (w2 e)) → ((e : G1.edgeSet) → Fin (w1 e)))
    (Ψ : ((e : G1.edgeSet) → Fin (w1 e)) → ((e : G2.edgeSet) → Fin (w2 e)))
    (δ : ((e : G2.edgeSet) → Fin (w2 e)) → Prop)
    (h1 : ∀ J, Φ (Ψ J) = J) (h2 : ∀ J, δ (Ψ J)) (h3 : ∀ J', δ J' → Ψ (Φ J') = J')
    (hprod : ∀ (i : Fin n → Fin d) J',
      (∏ v, φ2 v (i v) (fun e => J' ⟨e.1, G2.incidenceSet_subset v e.2⟩)) =
       if δ J' then ∏ v, φ1 v (i v) (fun e => Φ J' ⟨e.1, G1.incidenceSet_subset v e.2⟩) else 0) :
    tnState G2 w2 φ2 = tnState G1 w1 φ1 := by
  funext i
  unfold tnState
  simp only [hprod]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' Φ Ψ
  · intros; simp
  · intro J _; simp [h2]
  · intro J' hJ'; simp at hJ'; exact h3 J' hJ'
  · intro J _; exact h1 J
  · intros; rfl


/-- ℕ-value of an assignment at an unordered pair (0 off the edge set). -/
noncomputable def val {n : ℕ} {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ}
    (J : (e : H.edgeSet) → Fin (u e)) (f : Sym2 (Fin n)) : ℕ :=
  if h : f ∈ H.edgeSet then (J ⟨f, h⟩).val else 0

theorem val_lt_extW {n : ℕ} {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ}
    (J : (e : H.edgeSet) → Fin (u e)) (f : Sym2 (Fin n)) : val J f < extW H u f := by
  unfold val extW
  by_cases h : f ∈ H.edgeSet <;> simp [h]

theorem val_of_mem {n : ℕ} {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ}
    (J : (e : H.edgeSet) → Fin (u e)) (f : Sym2 (Fin n)) (h : f ∈ H.edgeSet) :
    val J f = (J ⟨f, h⟩).val := by
  unfold val; simp [h]

theorem extW_of_mem {n : ℕ} (H : SimpleGraph (Fin n)) (u : H.edgeSet → ℕ) (f : Sym2 (Fin n))
    (h : f ∈ H.edgeSet) : extW H u f = u ⟨f, h⟩ := by
  unfold extW; simp [h]

section reroute
variable {n : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) (x y z : Fin n)

theorem mem_reroute (f : Sym2 (Fin n)) (hzx : z ≠ x) (hzy : z ≠ y) :
    f ∈ (rerouteGraph G x y z).edgeSet ↔
      (f ∈ G.edgeSet ∧ f ≠ s(x, y)) ∨ f = s(x, z) ∨ f = s(y, z) := by
  unfold rerouteGraph
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨h1, _⟩
    rcases h1 with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, h2⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      exact Or.inr h1
  · rintro (⟨h1, h2⟩ | h1 | h1)
    · exact ⟨Or.inl ⟨h1, h2⟩, G.not_isDiag_of_mem_edgeSet h1⟩
    · subst h1; refine ⟨Or.inr (by simp), ?_⟩
      simp [Sym2.mk_isDiag_iff, Ne.symm hzx]
    · subst h1; refine ⟨Or.inr (by simp), ?_⟩
      simp [Sym2.mk_isDiag_iff, Ne.symm hzy]

/-- old value of an edge from new values. -/
noncomputable def oldVal (V : Sym2 (Fin n) → ℕ) (e : Sym2 (Fin n)) : ℕ :=
  if e = s(x, y) then V s(x, z) / extW G w s(x, z)
  else if e = s(x, z) then V s(x, z) % extW G w s(x, z)
  else if e = s(y, z) then V s(y, z) % extW G w s(y, z)
  else V e

noncomputable def newVal (V : Sym2 (Fin n) → ℕ) (f : Sym2 (Fin n)) : ℕ :=
  if f = s(x, z) then V s(x, z) + extW G w s(x, z) * V s(x, y)
  else if f = s(y, z) then V s(y, z) + extW G w s(y, z) * V s(x, y)
  else V f

variable {x y z}

theorem sym_ne1 (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : s(x, y) ≠ s(x, z) := by
  intro h; rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact hzy h.symm
  · exact hzx h1.symm
theorem sym_ne2 (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : s(x, y) ≠ s(y, z) := by
  intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hxy h1
  · exact hzx h1.symm
theorem sym_ne3 (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : s(x, z) ≠ s(y, z) := by
  intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hxy h1
  · exact hzx h1.symm

theorem rw_xz (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (h : s(x, z) ∈ (rerouteGraph G x y z).edgeSet) :
    rerouteWeight G w x y z ⟨s(x, z), h⟩ = extW G w s(x, y) * extW G w s(x, z) := by
  unfold rerouteWeight; simp

theorem rw_yz (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (h : s(y, z) ∈ (rerouteGraph G x y z).edgeSet) :
    rerouteWeight G w x y z ⟨s(y, z), h⟩ = extW G w s(x, y) * extW G w s(y, z) := by
  unfold rerouteWeight; simp [Ne.symm (sym_ne3 hxy hzx hzy)]

theorem rw_other (f : Sym2 (Fin n)) (h : f ∈ (rerouteGraph G x y z).edgeSet)
    (h1 : f ≠ s(x, z)) (h2 : f ≠ s(y, z)) :
    rerouteWeight G w x y z ⟨f, h⟩ = extW G w f := by
  unfold rerouteWeight; simp [h1, h2]


variable {G w}

theorem a_pos_of (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) :
    val J' s(x, z) < extW G w s(x, y) * extW G w s(x, z) ∧
    val J' s(y, z) < extW G w s(x, y) * extW G w s(y, z) := by
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  refine ⟨?_, ?_⟩
  · rw [val_of_mem J' _ hm1, ← rw_xz G w hxy hzx hzy hm1]; exact (J' _).2
  · rw [val_of_mem J' _ hm2, ← rw_yz G w hxy hzx hzy hm2]; exact (J' _).2

theorem val_other_lt (hzx : z ≠ x) (hzy : z ≠ y)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e))
    (f : Sym2 (Fin n)) (hf : f ∈ G.edgeSet) (h0 : f ≠ s(x, y)) (h1 : f ≠ s(x, z))
    (h2 : f ≠ s(y, z)) : val J' f < extW G w f := by
  have hm := (mem_reroute G x y z f hzx hzy).2 (Or.inl ⟨hf, h0⟩)
  rw [val_of_mem J' _ hm, ← rw_other G w f hm h1 h2]; exact (J' _).2

theorem oldVal_lt (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e))
    (e : G.edgeSet) : oldVal G w x y z (val J') e.1 < w e := by
  have hne := G.ne_of_adj hxy
  obtain ⟨b1, b2⟩ := a_pos_of hne hzx hzy (w := w) J'
  rw [← extW_of_mem G w e.1 e.2]
  unfold oldVal
  split_ifs with h0 h1 h2
  · rw [h0]
    have ha : 0 < extW G w s(x, z) := by
      rcases Nat.eq_zero_or_pos (extW G w s(x, z)) with h | h
      · rw [h] at b1; simp at b1
      · exact h
    rw [Nat.div_lt_iff_lt_mul ha]; exact b1
  · rw [h1]; apply Nat.mod_lt
    rcases Nat.eq_zero_or_pos (extW G w s(x, z)) with h | h
    · rw [h] at b1; simp at b1
    · exact h
  · rw [h2]; apply Nat.mod_lt
    rcases Nat.eq_zero_or_pos (extW G w s(y, z)) with h | h
    · rw [h] at b2; simp at b2
    · exact h
  · exact val_other_lt hzx hzy J' e.1 e.2 h0 h1 h2

theorem newVal_lt (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J : (e : G.edgeSet) → Fin (w e)) (f : (rerouteGraph G x y z).edgeSet) :
    newVal G w x y z (val J) f.1 < rerouteWeight G w x y z f := by
  have hne := G.ne_of_adj hxy
  have hq : val J s(x, y) < extW G w s(x, y) := val_lt_extW J _
  have ha : val J s(x, z) < extW G w s(x, z) := val_lt_extW J _
  have hb : val J s(y, z) < extW G w s(y, z) := val_lt_extW J _
  obtain ⟨f, hf⟩ := f
  unfold newVal
  split_ifs with h1 h2
  · subst h1; rw [rw_xz G w hne hzx hzy hf]
    have : val J s(x, z) + extW G w s(x, z) * val J s(x, y) <
        extW G w s(x, z) * (val J s(x, y) + 1) := by nlinarith
    calc _ < _ := this
      _ ≤ extW G w s(x, z) * extW G w s(x, y) := Nat.mul_le_mul_left _ hq
      _ = _ := Nat.mul_comm _ _
  · subst h2; rw [rw_yz G w hne hzx hzy hf]
    have : val J s(y, z) + extW G w s(y, z) * val J s(x, y) <
        extW G w s(y, z) * (val J s(x, y) + 1) := by nlinarith
    calc _ < _ := this
      _ ≤ extW G w s(y, z) * extW G w s(x, y) := Nat.mul_le_mul_left _ hq
      _ = _ := Nat.mul_comm _ _
  · rw [rw_other G w f hf h1 h2]
    exact val_lt_extW J f


noncomputable def PhiM (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) :
    (e : G.edgeSet) → Fin (w e) :=
  fun e => ⟨oldVal G w x y z (val J') e.1, oldVal_lt hxy hzx hzy J' e⟩

noncomputable def PsiM (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J : (e : G.edgeSet) → Fin (w e)) :
    (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e) :=
  fun f => ⟨newVal G w x y z (val J) f.1, newVal_lt hxy hzx hzy J f⟩

theorem val_Phi (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) (e : Sym2 (Fin n))
    (he : e ∈ G.edgeSet) : val (PhiM hxy hzx hzy J') e = oldVal G w x y z (val J') e := by
  rw [val_of_mem _ _ he]; rfl

theorem val_Psi (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (J : (e : G.edgeSet) → Fin (w e)) (f : Sym2 (Fin n))
    (hf : f ∈ (rerouteGraph G x y z).edgeSet) :
    val (PsiM hxy hzx hzy J) f = newVal G w x y z (val J) f := by
  rw [val_of_mem _ _ hf]; rfl

theorem val_not_mem {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ}
    (J : (e : H.edgeSet) → Fin (u e)) (f : Sym2 (Fin n)) (h : f ∉ H.edgeSet) : val J f = 0 := by
  unfold val; simp [h]

theorem extW_not_mem (f : Sym2 (Fin n)) (h : f ∉ G.edgeSet) : extW G w f = 1 := by
  unfold extW; simp [h]

theorem ext_of_val {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ}
    (J1 J2 : (e : H.edgeSet) → Fin (u e)) (h : ∀ f, f ∈ H.edgeSet → val J1 f = val J2 f) :
    J1 = J2 := by
  funext e; apply Fin.ext
  have := h e.1 e.2
  rwa [val_of_mem _ _ e.2, val_of_mem _ _ e.2] at this

theorem h1_law (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (J : (e : G.edgeSet) → Fin (w e)) :
    PhiM hxy hzx hzy (PsiM hxy hzx hzy J) = J := by
  have hne := G.ne_of_adj hxy
  have n1 := sym_ne1 hne hzx hzy; have n2 := sym_ne2 hne hzx hzy; have n3 := sym_ne3 hne hzx hzy
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  have ha : val J s(x, z) < extW G w s(x, z) := val_lt_extW J _
  have hb : val J s(y, z) < extW G w s(y, z) := val_lt_extW J _
  have ha0 : 0 < extW G w s(x, z) := by omega
  have hb0 : 0 < extW G w s(y, z) := by omega
  apply ext_of_val; intro e he
  rw [val_Phi _ _ _ _ e he]
  unfold oldVal
  rw [val_Psi _ _ _ _ _ hm1, val_Psi _ _ _ _ _ hm2]
  unfold newVal
  simp only [if_true, Ne.symm n3, if_false]
  split_ifs with h0 h1 h2
  · subst h0; rw [Nat.add_mul_div_left _ _ ha0, Nat.div_eq_of_lt ha]; simp
  · subst h1; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · subst h2; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · have hm := (mem_reroute G x y z e hzx hzy).2 (Or.inl ⟨he, h0⟩)
    rw [val_Psi _ _ _ _ _ hm]; unfold newVal; simp [h1, h2]

/-- the delta constraint -/
def deltaP (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) : Prop :=
  val J' s(x, z) / extW G w s(x, z) = val J' s(y, z) / extW G w s(y, z)

theorem h2_law (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (J : (e : G.edgeSet) → Fin (w e)) :
    deltaP (PsiM hxy hzx hzy J) := by
  have hne := G.ne_of_adj hxy
  have n3 := sym_ne3 hne hzx hzy
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  have ha : val J s(x, z) < extW G w s(x, z) := val_lt_extW J _
  have hb : val J s(y, z) < extW G w s(y, z) := val_lt_extW J _
  unfold deltaP
  rw [val_Psi _ _ _ _ _ hm1, val_Psi _ _ _ _ _ hm2]
  unfold newVal
  simp only [if_true, Ne.symm n3, if_false]
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb]

theorem h3_law (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) (hd : deltaP J') :
    PsiM hxy hzx hzy (PhiM hxy hzx hzy J') = J' := by
  have hne := G.ne_of_adj hxy
  have n1 := sym_ne1 hne hzx hzy; have n2 := sym_ne2 hne hzx hzy; have n3 := sym_ne3 hne hzx hzy
  have hxyE : s(x, y) ∈ G.edgeSet := hxy
  apply ext_of_val; intro f hf
  rw [val_Psi _ _ _ _ _ hf]
  unfold newVal
  have kxy : val (PhiM hxy hzx hzy J') s(x, y) = val J' s(x, z) / extW G w s(x, z) := by
    rw [val_Phi _ _ _ _ _ hxyE]; unfold oldVal; simp
  have kxz : val (PhiM hxy hzx hzy J') s(x, z) = val J' s(x, z) % extW G w s(x, z) := by
    by_cases h : s(x, z) ∈ G.edgeSet
    · rw [val_Phi _ _ _ _ _ h]; unfold oldVal; simp [Ne.symm n1]
    · rw [val_not_mem _ _ h, extW_not_mem _ h, Nat.mod_one]
  have kyz : val (PhiM hxy hzx hzy J') s(y, z) = val J' s(y, z) % extW G w s(y, z) := by
    by_cases h : s(y, z) ∈ G.edgeSet
    · rw [val_Phi _ _ _ _ _ h]; unfold oldVal; simp [Ne.symm n2, Ne.symm n3]
    · rw [val_not_mem _ _ h, extW_not_mem _ h, Nat.mod_one]
  split_ifs with h1 h2
  · subst h1; rw [kxz, kxy, Nat.mod_add_div]
  · subst h2; rw [kyz, kxy, hd, Nat.mod_add_div]
  · rcases (mem_reroute G x y z f hzx hzy).1 hf with ⟨hfE, h0⟩ | h | h
    · rw [val_Phi _ _ _ _ _ hfE]; unfold oldVal; simp [h0, h1, h2]
    · exact absurd h h1
    · exact absurd h h2


end reroute

section tens
variable {n d : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) (x y z : Fin n)

noncomputable def kv {v : Fin n} (k : (e : (rerouteGraph G x y z).incidenceSet v) →
    Fin (rerouteWeight G w x y z ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩))
    (f : Sym2 (Fin n)) : ℕ :=
  if h : f ∈ (rerouteGraph G x y z).incidenceSet v then (k ⟨f, h⟩).val else 0

noncomputable def oldLoc (v : Fin n) (k : (e : (rerouteGraph G x y z).incidenceSet v) →
    Fin (rerouteWeight G w x y z ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩))
    (e : Sym2 (Fin n)) : ℕ :=
  if e = s(x, y) then
    (if v = x then kv G w x y z k s(x, z) / extW G w s(x, z)
      else kv G w x y z k s(y, z) / extW G w s(y, z))
  else oldVal G w x y z (kv G w x y z k) e

noncomputable def phiNew (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) :
    (v : Fin n) → Fin d → ((e : (rerouteGraph G x y z).incidenceSet v) →
      Fin (rerouteWeight G w x y z ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩)) → ℂ :=
  fun v i k =>
    if h : ∀ e : G.incidenceSet v, oldLoc G w x y z v k e.1 < w ⟨e.1, G.incidenceSet_subset v e.2⟩ then
      (if v = z then
        (if kv G w x y z k s(x, z) / extW G w s(x, z) = kv G w x y z k s(y, z) / extW G w s(y, z)
          then 1 else 0) else 1) * φ v i (fun e => ⟨oldLoc G w x y z v k e.1, h e⟩)
    else 0

variable {G w x y z}

theorem kv_loc (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e))
    (v : Fin n) (f : Sym2 (Fin n)) (hf : f ∈ (rerouteGraph G x y z).edgeSet) (hv : v ∈ f) :
    kv G w x y z (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) f = val J' f := by
  unfold kv
  have : f ∈ (rerouteGraph G x y z).incidenceSet v := ⟨hf, hv⟩
  rw [dif_pos this, val_of_mem _ _ hf]

theorem oldLoc_eq (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) (hd : deltaP J')
    (v : Fin n) (e : Sym2 (Fin n)) (he : e ∈ G.incidenceSet v) :
    oldLoc G w x y z v (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) e =
      oldVal G w x y z (val J') e := by
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  obtain ⟨heE, hve⟩ := he
  unfold oldLoc
  split_ifs with h0 h1
  · subst h0; subst h1
    rw [kv_loc J' _ _ hm1 (Sym2.mem_mk_left _ _)]; unfold oldVal; simp
  · subst h0
    have hvy : v = y := by
      rcases Sym2.mem_iff.1 hve with h | h
      · exact absurd h h1
      · exact h
    subst hvy
    rw [kv_loc J' _ _ hm2 (Sym2.mem_mk_left _ _)]; unfold oldVal; simp only [if_true]
    exact hd.symm
  · unfold oldVal
    split_ifs with h2 h3
    · subst h2; rw [kv_loc J' _ _ hm1 hve]
    · subst h3; rw [kv_loc J' _ _ hm2 hve]
    · have hm := (mem_reroute G x y z e hzx hzy).2 (Or.inl ⟨heE, h0⟩)
      rw [kv_loc J' _ _ hm hve]

theorem factor_eq (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) (hd : deltaP J')
    (v : Fin n) (c : Fin d) :
    phiNew G w x y z φ v c (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) =
      φ v c (fun e => PhiM hxy hzx hzy J' ⟨e.1, G.incidenceSet_subset v e.2⟩) := by
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  have hb : ∀ e : G.incidenceSet v, oldLoc G w x y z v
      (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) e.1 <
        w ⟨e.1, G.incidenceSet_subset v e.2⟩ := by
    intro e; rw [oldLoc_eq hxy hzx hzy J' hd v e.1 e.2]
    exact oldVal_lt hxy hzx hzy J' ⟨e.1, G.incidenceSet_subset v e.2⟩
  unfold phiNew
  rw [dif_pos hb]
  have hfac : (if v = z then
        (if kv G w x y z (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) s(x, z) /
            extW G w s(x, z) = kv G w x y z
              (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) s(y, z) /
                extW G w s(y, z) then (1 : ℂ) else 0) else 1) = 1 := by
    split_ifs with h1 h2
    · rfl
    · subst h1
      exact absurd (by rw [kv_loc J' _ _ hm1 (Sym2.mem_mk_right _ _),
        kv_loc J' _ _ hm2 (Sym2.mem_mk_right _ _)]; exact hd) h2
    · rfl
  rw [hfac, one_mul]
  congr 1; funext e; apply Fin.ext
  exact oldLoc_eq hxy hzx hzy J' hd v e.1 e.2

theorem factor_zero (hzx : z ≠ x) (hzy : z ≠ y)
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) (hd : ¬ deltaP J')
    (c : Fin d) :
    phiNew G w x y z φ z c (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset z e.2⟩) = 0 := by
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  unfold phiNew
  split_ifs with h1 h2 h3
  · exact absurd (by rw [kv_loc J' _ _ hm1 (Sym2.mem_mk_right _ _),
      kv_loc J' _ _ hm2 (Sym2.mem_mk_right _ _)] at h3; exact h3) hd
  · simp
  · exact absurd rfl h2
  · rfl

theorem reroute_tns (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) :
    tnState (rerouteGraph G x y z) (rerouteWeight G w x y z) (phiNew G w x y z φ) =
      tnState G w φ := by
  apply transfer φ (phiNew G w x y z φ) (PhiM hxy hzx hzy) (PsiM hxy hzx hzy) deltaP
    (h1_law hxy hzx hzy) (h2_law hxy hzx hzy) (h3_law hxy hzx hzy)
  intro i J'
  by_cases hd : deltaP J'
  · rw [if_pos hd]
    exact Finset.prod_congr rfl (fun v _ => factor_eq hxy hzx hzy φ J' hd v (i v))
  · rw [if_neg hd]
    exact Finset.prod_eq_zero (Finset.mem_univ z) (factor_zero hzx hzy φ J' hd (i z))

end tens

theorem tns_pos {n d : ℕ} {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ} {ψ : (Fin n → Fin d) → ℂ}
    (hψ : ψ ∈ TNS d H u) (e : H.edgeSet) : 1 ≤ u e := by
  by_contra h0
  have h : u e = 0 := by omega
  obtain ⟨⟨φ, rfl⟩, hn⟩ := hψ
  haveI : IsEmpty ((e : H.edgeSet) → Fin (u e)) := ⟨fun J => absurd (J e).2 (by omega)⟩
  have hz : ∀ i, tnState H u φ i = 0 := by
    intro i; unfold tnState; simp
  simp [hz] at hn

theorem tns_chi {n d : ℕ} {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ} {ψ : (Fin n → Fin d) → ℂ}
    (hψ : ψ ∈ TNS d H u) (χ : ℕ) (hχ : ∀ e, u e ≤ χ) : ψ ∈ TNSchi d H χ :=
  Set.mem_iUnion₂.2 ⟨u, fun e => ⟨tns_pos hψ e, hχ e⟩, hψ⟩

theorem reroute_mem {n d : ℕ} {G : SimpleGraph (Fin n)} {w : G.edgeSet → ℕ}
    {ψ : (Fin n → Fin d) → ℂ} (hψ : ψ ∈ TNS d G w) {x y z : Fin n} (hxy : G.Adj x y)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    ψ ∈ TNS d (rerouteGraph G x y z) (rerouteWeight G w x y z) := by
  obtain ⟨⟨φ, rfl⟩, hn⟩ := hψ
  exact ⟨⟨phiNew G w x y z φ, (reroute_tns hxy hzx hzy φ).symm⟩, hn⟩

end AgnosticTNS.Supplement.RR

open AgnosticTNS AgnosticTNS.Supplement

theorem solution (n d : ℕ) (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNS d G w) (x y z : Fin n) (hxy : G.Adj x y)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    ψ ∈ TNS d (rerouteGraph G x y z) (rerouteWeight G w x y z) ∧
      ψ ∈ TNSchi d (rerouteGraph G x y z) (max 1 (sSup (Set.range (rerouteWeight G w x y z)))) := by
  have h := RR.reroute_mem hψ hxy hzx hzy
  refine ⟨h, RR.tns_chi h _ (fun e => ?_)⟩
  exact le_trans (le_csSup (Set.finite_range _).bddAbove ⟨e, rfl⟩) (le_max_right _ _)
