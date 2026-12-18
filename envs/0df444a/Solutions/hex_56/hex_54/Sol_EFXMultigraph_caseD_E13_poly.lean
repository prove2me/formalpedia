-- Prove2me | solution 1 for EFXMultigraph.caseD_E13_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:29:10.496792+00:00
-- url     : https://prove2.me/submissions/d2e097d2-1de6-437a-b1e4-8990879f37e4

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_58.hex_cf.Thm_EFXMultigraph_lemma_A_4

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PKG_EF

open EFXMultigraph

variable {n m : ℕ}

/-! ## Incidence of goods -/

section Incidence

variable (Γ : Multigraph n m)

lemma mem_Eij {x y : Fin n} {g : Fin m} : g ∈ Γ.Eij x y ↔ Γ.ends g = s(x, y) := by
  simp [Multigraph.Eij]

lemma mem_E {i : Fin n} {g : Fin m} : g ∈ Γ.E i ↔ i ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_comm (x y : Fin n) : Γ.Eij x y = Γ.Eij y x := by
  ext g; simp only [mem_Eij, Sym2.eq_swap]

lemma sub_inter_left {B : Finset (Fin m)} {x y : Fin n} (h : B ⊆ Γ.Eij x y) :
    B ∩ Γ.E x = B := by
  ext g; constructor
  · intro hg; exact (Finset.mem_inter.1 hg).1
  · intro hg
    refine Finset.mem_inter.2 ⟨hg, ?_⟩
    rw [mem_E, (mem_Eij Γ).1 (h hg)]; exact Sym2.mem_mk_left x y

lemma sub_inter_right {B : Finset (Fin m)} {x y : Fin n} (h : B ⊆ Γ.Eij x y) :
    B ∩ Γ.E y = B := by
  rw [Eij_comm] at h; exact sub_inter_left Γ h

lemma sub_inter_other {B : Finset (Fin m)} {x y i : Fin n} (h : B ⊆ Γ.Eij x y)
    (hx : i ≠ x) (hy : i ≠ y) : B ∩ Γ.E i = ∅ := by
  ext g
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hg hi
  rw [mem_E, (mem_Eij Γ).1 (h hg), Sym2.mem_iff] at hi
  rcases hi with hi | hi
  · exact hx hi
  · exact hy hi

lemma disj_of_sub {B C : Finset (Fin m)} {x y x' y' : Fin n} (hB : B ⊆ Γ.Eij x y)
    (hC : C ⊆ Γ.Eij x' y') (hne : s(x, y) ≠ s(x', y')) : Disjoint B C := by
  rw [Finset.disjoint_left]
  intro g hgB hgC
  exact hne (((mem_Eij Γ).1 (hB hgB)).symm.trans ((mem_Eij Γ).1 (hC hgC)))

end Incidence

section Units

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma a_sub (x y : Fin n) : U.a x y ⊆ I.graph.Eij x y := by
  rw [← U.cover]; exact Finset.subset_union_left

lemma b_sub (x y : Fin n) : U.b x y ⊆ I.graph.Eij x y := by
  rw [← U.cover]; exact Finset.subset_union_right

lemma a_inter_left (x y : Fin n) : U.a x y ∩ I.graph.E x = U.a x y :=
  sub_inter_left _ (a_sub U x y)
lemma a_inter_right (x y : Fin n) : U.a x y ∩ I.graph.E y = U.a x y :=
  sub_inter_right _ (a_sub U x y)
lemma a_inter_other {x y i : Fin n} (hx : i ≠ x) (hy : i ≠ y) : U.a x y ∩ I.graph.E i = ∅ :=
  sub_inter_other _ (a_sub U x y) hx hy
lemma b_inter_left (x y : Fin n) : U.b x y ∩ I.graph.E x = U.b x y :=
  sub_inter_left _ (b_sub U x y)
lemma b_inter_right (x y : Fin n) : U.b x y ∩ I.graph.E y = U.b x y :=
  sub_inter_right _ (b_sub U x y)
lemma b_inter_other {x y i : Fin n} (hx : i ≠ x) (hy : i ≠ y) : U.b x y ∩ I.graph.E i = ∅ :=
  sub_inter_other _ (b_sub U x y) hx hy
lemma E_inter_left (x y : Fin n) : I.graph.Eij x y ∩ I.graph.E x = I.graph.Eij x y :=
  sub_inter_left _ (subset_refl _)
lemma E_inter_right (x y : Fin n) : I.graph.Eij x y ∩ I.graph.E y = I.graph.Eij x y :=
  sub_inter_right _ (subset_refl _)
lemma E_inter_other {x y i : Fin n} (hx : i ≠ x) (hy : i ≠ y) :
    I.graph.Eij x y ∩ I.graph.E i = ∅ :=
  sub_inter_other _ (subset_refl _) hx hy

/-- Balance: `v_i(b_{j,i}) ≤ v_i(a_{i,j})`. -/
lemma b_ji_le (i j : Fin n) : I.v i (U.b j i) ≤ I.v i (U.a i j) :=
  (le_max_right _ _).trans (U.balanced i j).1
/-- Balance: `v_i(a_{j,i}) ≤ v_i(a_{i,j})`. -/
lemma a_ji_le (i j : Fin n) : I.v i (U.a j i) ≤ I.v i (U.a i j) :=
  (le_max_left _ _).trans (U.balanced i j).1
/-- Balance: `v_i(b_{i,j}) ≤ v_i(b_{j,i})`. -/
lemma b_ij_le_b_ji (i j : Fin n) : I.v i (U.b i j) ≤ I.v i (U.b j i) :=
  (U.balanced i j).2.trans (min_le_right _ _)

lemma mono' {i : Fin n} {S T : Finset (Fin m)} (h : S ⊆ T) : I.v i S ≤ I.v i T :=
  I.mono i S T h

/-- No envy implies no strong envy. -/
lemma noSE_of_le {i : Fin n} {S T : Finset (Fin m)} (h : I.v i S ≤ I.v i T) :
    ¬ StronglyEnviesBundle (I.v i) T S := by
  rintro ⟨g, hg, hlt⟩
  have := I.mono i (S.erase g) S (Finset.erase_subset g S)
  linarith

/-- No envy, after restricting the envied bundle to the goods incident to the agent. -/
lemma noSE_of_inter_le {i : Fin n} {S T : Finset (Fin m)}
    (h : I.v i (S ∩ I.graph.E i) ≤ I.v i T) : ¬ StronglyEnviesBundle (I.v i) T S := by
  apply noSE_of_le
  rw [I.supported i S]; exact h

/-- Observation 2.1 for an agent of a cancelable instance. -/
lemma obs21 (hI : I.Cancelable) {i : Fin n} {S T Q R : Finset (Fin m)}
    (hST : I.v i S ≤ I.v i T) (hQR : I.v i Q ≤ I.v i R) (hdisj : Disjoint (S ∪ T) (Q ∪ R)) :
    I.v i (S ∪ Q) ≤ I.v i (T ∪ R) :=
  observation_2_1 I.toFairDivisionInstance i (hI i) S T Q R hST hQR hdisj

end Units

/-! ## Allocations to four agents -/

section Alloc4

/-- The allocation giving `xP, xQ, xV, xR` to `P, Q, V, R` (and `xR` to anybody else). -/
def mk4 (P Q V R : Fin n) (xP xQ xV xR : Finset (Fin m)) : Alloc n m :=
  fun x => if x = P then xP else if x = Q then xQ else if x = V then xV else xR

/-- Four distinct agents that are all the agents. -/
structure Distinct4 (P Q V R : Fin n) : Prop where
  PQ : P ≠ Q
  PV : P ≠ V
  PR : P ≠ R
  QV : Q ≠ V
  QR : Q ≠ R
  VR : V ≠ R
  cov : ∀ x, x = P ∨ x = Q ∨ x = V ∨ x = R

variable {P Q V R : Fin n} (hd : Distinct4 P Q V R) (xP xQ xV xR : Finset (Fin m))
include hd

omit hd in
lemma mk4_P : mk4 P Q V R xP xQ xV xR P = xP := by simp [mk4]
lemma mk4_Q : mk4 P Q V R xP xQ xV xR Q = xQ := by simp [mk4, hd.PQ.symm]
lemma mk4_V : mk4 P Q V R xP xQ xV xR V = xV := by simp [mk4, hd.PV.symm, hd.QV.symm]
lemma mk4_R : mk4 P Q V R xP xQ xV xR R = xR := by
  simp [mk4, hd.PR.symm, hd.QR.symm, hd.VR.symm]

omit hd in
lemma ne_of_ne_sym {x y : Fin n} (h : x ≠ y) : y ≠ x := fun e => h e.symm

lemma completeEFX_mk4 {I : MultigraphInstance n m}
    (dPQ : Disjoint xP xQ) (dPV : Disjoint xP xV) (dPR : Disjoint xP xR)
    (dQV : Disjoint xQ xV) (dQR : Disjoint xQ xR) (dVR : Disjoint xV xR)
    (cPQ : I.graph.Eij P Q ⊆ xP ∪ xQ ∪ xV ∪ xR) (cPV : I.graph.Eij P V ⊆ xP ∪ xQ ∪ xV ∪ xR)
    (cPR : I.graph.Eij P R ⊆ xP ∪ xQ ∪ xV ∪ xR) (cQV : I.graph.Eij Q V ⊆ xP ∪ xQ ∪ xV ∪ xR)
    (cQR : I.graph.Eij Q R ⊆ xP ∪ xQ ∪ xV ∪ xR) (cVR : I.graph.Eij V R ⊆ xP ∪ xQ ∪ xV ∪ xR)
    (ePQ : ¬ StronglyEnviesBundle (I.v P) xP xQ) (ePV : ¬ StronglyEnviesBundle (I.v P) xP xV)
    (ePR : ¬ StronglyEnviesBundle (I.v P) xP xR) (eQP : ¬ StronglyEnviesBundle (I.v Q) xQ xP)
    (eQV : ¬ StronglyEnviesBundle (I.v Q) xQ xV) (eQR : ¬ StronglyEnviesBundle (I.v Q) xQ xR)
    (eVP : ¬ StronglyEnviesBundle (I.v V) xV xP) (eVQ : ¬ StronglyEnviesBundle (I.v V) xV xQ)
    (eVR : ¬ StronglyEnviesBundle (I.v V) xV xR) (eRP : ¬ StronglyEnviesBundle (I.v R) xR xP)
    (eRQ : ¬ StronglyEnviesBundle (I.v R) xR xQ) (eRV : ¬ StronglyEnviesBundle (I.v R) xR xV) :
    IsCompleteEFX I.v (mk4 P Q V R xP xQ xV xR) := by
  have hP := mk4_P (P := P) (Q := Q) (V := V) (R := R) xP xQ xV xR
  have hQ := mk4_Q hd xP xQ xV xR
  have hV := mk4_V hd xP xQ xV xR
  have hR := mk4_R hd xP xQ xV xR
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rcases hd.cov i with rfl | rfl | rfl | rfl <;> rcases hd.cov j with rfl | rfl | rfl | rfl <;>
      simp only [hP, hQ, hV, hR] <;>
      first
        | exact absurd rfl hij
        | assumption
        | exact Disjoint.symm (by assumption)
  · rw [IsComplete, Finset.eq_univ_iff_forall]
    intro g
    simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and]
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (I.graph.ends g)
    have hg : g ∈ I.graph.Eij x y := (mem_Eij I.graph).2 hxy.symm
    have hxy' : x ≠ y := by
      intro e; subst e
      exact I.graph.loopless g (hxy ▸ Sym2.mk_isDiag_iff.2 rfl)
    have hall : g ∈ xP ∪ xQ ∪ xV ∪ xR := by
      rcases hd.cov x with rfl | rfl | rfl | rfl <;> rcases hd.cov y with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hxy'
          | exact cPQ hg | exact cPV hg | exact cPR hg | exact cQV hg | exact cQR hg | exact cVR hg
          | exact cPQ (Eij_comm I.graph _ _ ▸ hg) | exact cPV (Eij_comm I.graph _ _ ▸ hg)
          | exact cPR (Eij_comm I.graph _ _ ▸ hg) | exact cQV (Eij_comm I.graph _ _ ▸ hg)
          | exact cQR (Eij_comm I.graph _ _ ▸ hg) | exact cVR (Eij_comm I.graph _ _ ▸ hg)
    simp only [Finset.mem_union] at hall
    rcases hall with ((h | h) | h) | h
    · exact ⟨P, by rw [hP]; exact h⟩
    · exact ⟨Q, by rw [hQ]; exact h⟩
    · exact ⟨V, by rw [hV]; exact h⟩
    · exact ⟨R, by rw [hR]; exact h⟩
  · intro i j hij
    unfold StronglyEnvies
    rcases hd.cov i with rfl | rfl | rfl | rfl <;> rcases hd.cov j with rfl | rfl | rfl | rfl <;>
      simp only [hP, hQ, hV, hR] <;>
      first
        | exact absurd rfl hij
        | assumption

end Alloc4

/-! ## The facts used by the proof of Lemma E.13 -/

section Facts

variable {I : MultigraphInstance n m} (U : UnitBundles I)

/-- The facts about `X` used in the proof of Lemma E.13, for the paper's agents `p = P`,
`q = Q` (`q_k`), `v = V` (`q_1`) and `r = R` (`r_1`). They do not mention `X` any more. -/
structure E13Facts (P Q V R : Fin n) : Prop where
  hd : Distinct4 P Q V R
  rRP : I.v R (U.a R P) ≤ I.v R (U.a R Q)
  rRV : I.v R (U.a R V) ≤ I.v R (U.a R Q)
  qQV : I.v Q (U.a Q V) ≤ I.v Q (U.a Q P)
  qQR : I.v Q (U.a Q R) ≤ I.v Q (U.a Q P)
  vVR : I.v V (U.a V R) ≤ I.v V (U.a V P)
  pPV : I.v P (U.a P V) ≤ I.v P (U.a P Q)
  pPR : I.v P (U.a P R) ≤ I.v P (U.a P Q)
  e1 : I.v Q (U.b P Q ∪ U.a Q V ∪ U.b R Q) ≤ I.v Q (U.a Q P)
  e8 : I.v R (U.b Q R ∪ U.a R P ∪ U.a R V) < I.v R (U.a R Q ∪ U.b P R ∪ U.b V R)

omit U in
lemma noSE_mono_left {v : Finset (Fin m) → ℝ} {S T Z : Finset (Fin m)}
    (h : ¬ StronglyEnviesBundle v S Z) (hST : v S ≤ v T) : ¬ StronglyEnviesBundle v T Z := by
  rintro ⟨g, hg, hlt⟩
  exact h ⟨g, hg, lt_of_le_of_lt hST hlt⟩

omit U in
lemma obs21_3 (hI : I.Cancelable) {i : Fin n} {S1 S2 S3 T1 T2 T3 : Finset (Fin m)}
    (h1 : I.v i S1 ≤ I.v i T1) (h2 : I.v i S2 ≤ I.v i T2) (h3 : I.v i S3 ≤ I.v i T3)
    (d12 : Disjoint (S1 ∪ T1) (S2 ∪ T2)) (d3 : Disjoint (S1 ∪ T1 ∪ (S2 ∪ T2)) (S3 ∪ T3)) :
    I.v i (S1 ∪ S2 ∪ S3) ≤ I.v i (T1 ∪ T2 ∪ T3) := by
  have h12 := obs21 hI h1 h2 d12
  refine obs21 hI h12 h3 ?_
  refine d3.mono_left ?_
  intro g hg
  simp only [Finset.mem_union] at hg ⊢
  tauto

lemma cov_ab {x y : Fin n} {S : Finset (Fin m)} (h1 : U.a x y ⊆ S) (h2 : U.b x y ⊆ S) :
    I.graph.Eij x y ⊆ S := by
  rw [← U.cover x y]; exact Finset.union_subset h1 h2

lemma cov_ba {x y : Fin n} {S : Finset (Fin m)} (h1 : U.a y x ⊆ S) (h2 : U.b y x ⊆ S) :
    I.graph.Eij x y ⊆ S := by
  rw [Eij_comm, ← U.cover y x]; exact Finset.union_subset h1 h2

omit U in
lemma cov_full (Γ : Multigraph n m) {x y : Fin n} {S : Finset (Fin m)} (h : Γ.Eij y x ⊆ S) :
    Γ.Eij x y ⊆ S := by
  rw [Eij_comm]; exact h

omit U in
lemma cov_Y (Γ : Multigraph n m) {x y : Fin n} {S Y : Finset (Fin m)} (hY : Y ⊆ Γ.Eij y x)
    (h1 : Y ⊆ S) (h2 : Γ.Eij y x \ Y ⊆ S) : Γ.Eij x y ⊆ S := by
  rw [Eij_comm, ← Finset.union_sdiff_of_subset hY]; exact Finset.union_subset h1 h2

variable {U}

lemma q1_of (hI : I.Cancelable) {P Q V R : Fin n} (F : E13Facts U P Q V R) :
    I.v Q (U.b Q P ∪ U.a Q V ∪ U.b R Q) ≤ I.v Q (U.a Q P) := by
  have hd := F.hd
  have hPQ := hd.PQ; have hPV := hd.PV; have hPR := hd.PR
  have hQV := hd.QV; have hQR := hd.QR; have hVR := hd.VR
  have hQP := hPQ.symm; have hVP := hPV.symm; have hRP := hPR.symm
  have hVQ := hQV.symm; have hRQ := hQR.symm; have hRV := hVR.symm
  exact (obs21_3 hI (b_ij_le_b_ji U Q P) le_rfl le_rfl (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV])) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))).trans F.e1

lemma e8'_of (hI : I.Cancelable) {P Q V R : Fin n} (F : E13Facts U P Q V R) :
    I.v R (U.b Q R ∪ U.a R P ∪ U.a R V) < I.v R (U.a R Q ∪ U.b P R ∪ U.a R V) := by
  have hd := F.hd
  have hPQ := hd.PQ; have hPV := hd.PV; have hPR := hd.PR
  have hQV := hd.QV; have hQR := hd.QR; have hVR := hd.VR
  have hQP := hPQ.symm; have hVP := hPV.symm; have hRP := hPR.symm
  have hVQ := hQV.symm; have hRQ := hQR.symm; have hRV := hVR.symm
  exact F.e8.trans_le (obs21 hI le_rfl (b_ji_le U R V) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV])))

lemma rD3_of (hI : I.Cancelable) {P Q V R : Fin n} (F : E13Facts U P Q V R) :
    I.v R (U.a P R ∪ U.b R Q ∪ U.b R V) ≤ I.v R (U.b Q R ∪ U.a R P ∪ U.a R V) := by
  have hd := F.hd
  have hPQ := hd.PQ; have hPV := hd.PV; have hPR := hd.PR
  have hQV := hd.QV; have hQR := hd.QR; have hVR := hd.VR
  have hQP := hPQ.symm; have hVP := hPV.symm; have hRP := hPR.symm
  have hVQ := hQV.symm; have hRQ := hQR.symm; have hRV := hVR.symm
  exact (obs21_3 hI (a_ji_le U R P) (b_ij_le_b_ji U R Q) (U.a_ge_b R V) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV])) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))).trans
    (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))

/-- The facts about `Y = MinimalGreater_q(E_{v,q}, a_{q,p})` used in Case 1 (Lemma E.12 and
Lemma A.4). -/
lemma yfacts (hI : I.Cancelable) {P Q V R : Fin n} (F : E13Facts U P Q V R) (Y : Finset (Fin m))
    (hY : IsMinimalGreater (I.v Q) (I.graph.Eij V Q) (U.a Q P) Y)
    (h1 : I.v Q (U.a Q P) < I.v Q (I.graph.Eij V Q)) :
    Y ⊆ I.graph.Eij V Q ∧ I.v Q (U.a Q P) < I.v Q Y ∧
      (∀ g ∈ Y, I.v Q (Y.erase g) ≤ I.v Q (U.a Q P)) ∧
      I.v Q (I.graph.Eij V Q \ Y) ≤ I.v Q (U.a Q V) := by
  have key : ∀ Z, Relation.ReflTransGen (MinimalGreaterStep (I.v Q) (U.a Q P)) (I.graph.Eij V Q) Z →
      Z ⊆ I.graph.Eij V Q ∧ I.v Q (U.a Q P) < I.v Q Z := by
    intro Z hZ
    induction hZ with
    | refl => exact ⟨subset_refl _, h1⟩
    | tail _ hstep ih =>
      obtain ⟨g, _, hlt, rfl⟩ := hstep
      exact ⟨(Finset.erase_subset _ _).trans ih.1, hlt⟩
  obtain ⟨hsub, hgt⟩ := key Y hY.1
  have hstop : ∀ g ∈ Y, I.v Q (Y.erase g) ≤ I.v Q (U.a Q P) := fun g hg => not_lt.1 (hY.2 g hg)
  refine ⟨hsub, hgt, hstop, ?_⟩
  -- Lemma A.4 for the partitions `(Y, E \ Y)` and `(a_{q,v}, b_{q,v})` of `E_{q,v}`
  have hA4 := (lemma_A_4 (I.v Q) (I.nonneg Q) (I.mono Q) (hI Q) (I.graph.Eij V Q) Y
    (I.graph.Eij V Q \ Y) (U.a Q V) (U.b Q V) ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub⟩
    ⟨U.disjoint Q V, by rw [U.cover, Eij_comm]⟩).1
  have hab := U.a_ge_b Q V
  have hqv := F.qQV
  by_contra hcon
  push Not at hcon
  have hmin : min (I.v Q (U.a Q V)) (I.v Q (U.b Q V)) <
      min (I.v Q Y) (I.v Q (I.graph.Eij V Q \ Y)) := by
    rw [min_eq_right hab]
    exact lt_min (by linarith) (by linarith)
  have := hA4 hmin
  have h3 : I.v Q Y ≤ max (I.v Q (U.a Q V)) (I.v Q (U.b Q V)) := (le_max_left _ _).trans this
  rw [max_eq_left hab] at h3
  linarith

end Facts

section Cases
variable {I : MultigraphInstance n m} (U : UnitBundles I)
/-- Candidate allocation `c11` of Lemma E.13. -/
noncomputable def c11 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (P Q V R : Fin n)
    (Y : Finset (Fin m)) : Alloc n m :=
  mk4 P Q V R (a P Q ∪ b V P ∪ b R P) (b P Q ∪ Y ∪ b R Q)
    (a V P ∪ (Γ.Eij V Q \ Y) ∪ a V R) (a R Q ∪ a R P ∪ b V R)

set_option maxHeartbeats 1000000 in
lemma c11_good (hI : I.Cancelable) {P Q V R : Fin n} (F : E13Facts U P Q V R)
    (Y : Finset (Fin m)) (hY : IsMinimalGreater (I.v Q) (I.graph.Eij V Q) (U.a Q P) Y)
    (h1 : I.v Q (U.a Q P) < I.v Q (I.graph.Eij V Q))
    (h11 : I.v V Y ≤ I.v V (U.a V P ∪ (I.graph.Eij V Q \ Y) ∪ U.a V R)) :
    IsCompleteEFX I.v (c11 I.graph U.a U.b P Q V R Y) := by
  have hd := F.hd
  have hPQ := hd.PQ; have hPV := hd.PV; have hPR := hd.PR
  have hQV := hd.QV; have hQR := hd.QR; have hVR := hd.VR
  have hQP := hPQ.symm; have hVP := hPV.symm; have hRP := hPR.symm
  have hVQ := hQV.symm; have hRQ := hQR.symm; have hRV := hVR.symm

  have q1 := q1_of hI F
  have e8' := e8'_of hI F
  have rD3 := rD3_of hI F
  obtain ⟨hYsub, hYgt, hYstop, hYc⟩ := yfacts hI F Y hY h1
  have hYQ := sub_inter_right I.graph hYsub
  have hYV := sub_inter_left I.graph hYsub
  have hYP := sub_inter_other I.graph hYsub hPV hPQ
  have hYR := sub_inter_other I.graph hYsub hRV hRQ
  have hYcsub : I.graph.Eij V Q \ Y ⊆ I.graph.Eij V Q := Finset.sdiff_subset
  have hYcQ := sub_inter_right I.graph hYcsub
  have hYcV := sub_inter_left I.graph hYcsub
  have hYcP := sub_inter_other I.graph hYcsub hPV hPQ
  have hYcR := sub_inter_other I.graph hYcsub hRV hRQ
  apply completeEFX_mk4 hd
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact cov_ab U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_Y I.graph hYsub (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ab U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b P Q).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U P V).trans (F.pPV.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U P R).trans (F.pPR.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U Q P).trans (hYgt.le.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact hYc.trans (F.qQV.trans (hYgt.le.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U Q R).trans (F.qQR.trans (hYgt.le.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b V P).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact h11
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b V R).trans (F.vVR.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b R P).trans (F.rRP.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b R Q).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U R V).trans (F.rRV.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))

/-- Candidate allocation `c12` of Lemma E.13. -/
noncomputable def c12 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (P Q V R : Fin n)
    (Y : Finset (Fin m)) : Alloc n m :=
  mk4 P Q V R (b Q P ∪ a P V ∪ a P R ∪ b R Q ∪ b R V ∪ (Γ.Eij V Q \ Y)) (a Q P)
    (Y) (a R Q ∪ b P R ∪ a R V ∪ b P V)

set_option maxHeartbeats 1000000 in
lemma c12_good (hI : I.Cancelable) {P Q V R : Fin n} (F : E13Facts U P Q V R)
    (Y : Finset (Fin m)) (hY : IsMinimalGreater (I.v Q) (I.graph.Eij V Q) (U.a Q P) Y)
    (h1 : I.v Q (U.a Q P) < I.v Q (I.graph.Eij V Q))
    (h12 : I.v V (U.a V P ∪ (I.graph.Eij V Q \ Y) ∪ U.a V R) < I.v V Y) :
    IsCompleteEFX I.v (c12 I.graph U.a U.b P Q V R Y) := by
  have hd := F.hd
  have hPQ := hd.PQ; have hPV := hd.PV; have hPR := hd.PR
  have hQV := hd.QV; have hQR := hd.QR; have hVR := hd.VR
  have hQP := hPQ.symm; have hVP := hPV.symm; have hRP := hPR.symm
  have hVQ := hQV.symm; have hRQ := hQR.symm; have hRV := hVR.symm

  have q1 := q1_of hI F
  have e8' := e8'_of hI F
  have rD3 := rD3_of hI F
  obtain ⟨hYsub, hYgt, hYstop, hYc⟩ := yfacts hI F Y hY h1
  have hYQ := sub_inter_right I.graph hYsub
  have hYV := sub_inter_left I.graph hYsub
  have hYP := sub_inter_other I.graph hYsub hPV hPQ
  have hYR := sub_inter_other I.graph hYsub hRV hRQ
  have hYcsub : I.graph.Eij V Q \ Y ⊆ I.graph.Eij V Q := Finset.sdiff_subset
  have hYcQ := sub_inter_right I.graph hYcsub
  have hYcV := sub_inter_left I.graph hYcsub
  have hYcP := sub_inter_other I.graph hYcsub hPV hPQ
  have hYcR := sub_inter_other I.graph hYcsub hRV hRQ
  apply completeEFX_mk4 hd
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ab U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ab U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_Y I.graph hYsub (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact noSE_mono_left (U.feasible Q P).2 (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (obs21 hI (U.a_ge_b P R) (U.a_ge_b P V) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (obs21_3 hI le_rfl le_rfl hYc (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV])) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))).trans ((mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)).trans q1)
  · rintro ⟨g, hg, hlt⟩
    exact absurd (hYstop g hg) (not_le.2 hlt)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U Q R).trans F.qQR
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact ((obs21_3 hI (a_ji_le U V P) (b_ji_le U V R) le_rfl (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV])) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))).trans h12.le
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact ((obs21 hI (a_ji_le U V R) (b_ji_le U V P) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))).trans h12.le
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (rD3.trans e8'.le).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, hYQ, hYV, hYP, hYR, hYcQ, hYcV, hYcP, hYcR, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)

/-- Candidate allocation `c21` of Lemma E.13. -/
noncomputable def c21 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (P Q V R : Fin n)
    (Y : Finset (Fin m)) : Alloc n m :=
  mk4 P Q V R (b Q P ∪ a P V ∪ a P R ∪ b R Q) (a Q P)
    (Γ.Eij V Q ∪ b P V ∪ b R V) (a R Q ∪ a R V ∪ b P R)

set_option maxHeartbeats 1000000 in
lemma c21_good (hI : I.Cancelable) {P Q V R : Fin n} (F : E13Facts U P Q V R)
    (Y : Finset (Fin m)) (h2 : I.v Q (I.graph.Eij V Q) ≤ I.v Q (U.a Q P))
    (h21 : I.v V (U.a V P) < I.v V (I.graph.Eij V Q ∪ U.b P V ∪ U.b R V)) :
    IsCompleteEFX I.v (c21 I.graph U.a U.b P Q V R Y) := by
  have hd := F.hd
  have hPQ := hd.PQ; have hPV := hd.PV; have hPR := hd.PR
  have hQV := hd.QV; have hQR := hd.QR; have hVR := hd.VR
  have hQP := hPQ.symm; have hVP := hPV.symm; have hRP := hPR.symm
  have hVQ := hQV.symm; have hRQ := hQR.symm; have hRV := hVR.symm

  have q1 := q1_of hI F
  have e8' := e8'_of hI F
  have rD3 := rD3_of hI F
  apply completeEFX_mk4 hd
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ab U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ab U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_full I.graph (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact noSE_mono_left (U.feasible Q P).2 (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b P V).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b P R).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)).trans q1
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact h2
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U Q R).trans F.qQR
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U V P).trans h21.le
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U V R).trans (F.vVR.trans h21.le)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact ((mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)).trans (rD3.trans e8'.le)).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b R V).trans (F.rRV.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))

/-- Candidate allocation `c22` of Lemma E.13. -/
noncomputable def c22 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (P Q V R : Fin n)
    (Y : Finset (Fin m)) : Alloc n m :=
  mk4 P Q V R (a P Q ∪ b V P ∪ a P R) (Γ.Eij V Q ∪ b P Q ∪ b R Q)
    (a V P ∪ b R V) (a R Q ∪ a R V ∪ b P R)

set_option maxHeartbeats 1000000 in
lemma c22_good (hI : I.Cancelable) {P Q V R : Fin n} (F : E13Facts U P Q V R)
    (Y : Finset (Fin m)) (h2' : I.v V (I.graph.Eij V Q ∪ U.b P V ∪ U.b R V) ≤ I.v V (U.a V P))
    (h22 : I.v Q (U.a Q P) < I.v Q (I.graph.Eij V Q ∪ U.b P Q ∪ U.b R Q)) :
    IsCompleteEFX I.v (c22 I.graph U.a U.b P Q V R Y) := by
  have hd := F.hd
  have hPQ := hd.PQ; have hPV := hd.PV; have hPR := hd.PR
  have hQV := hd.QV; have hQR := hd.QR; have hVR := hd.VR
  have hQP := hPQ.symm; have hVP := hPV.symm; have hRP := hPR.symm
  have hVQ := hQV.symm; have hRQ := hQR.symm; have hRV := hVR.symm

  have q1 := q1_of hI F
  have e8' := e8'_of hI F
  have rD3 := rD3_of hI F
  apply completeEFX_mk4 hd
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact cov_ab U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ab U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_full I.graph (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b P Q).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U P V).trans (F.pPV.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b P R).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U Q P).trans h22.le
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U Q R).trans (F.qQR.trans h22.le)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b V P).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)).trans (h2'.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U V R).trans (F.vVR.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U R P).trans (F.rRP.trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b R Q).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b R V).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))

/-- Candidate allocation `c23` of Lemma E.13. -/
noncomputable def c23 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (P Q V R : Fin n)
    (Y : Finset (Fin m)) : Alloc n m :=
  mk4 P Q V R (b Q P ∪ b V P ∪ a P R ∪ Γ.Eij V Q ∪ b R V ∪ b R Q) (a Q P)
    (a V P) (a R Q ∪ a R V ∪ b P R)

set_option maxHeartbeats 1000000 in
lemma c23_good (hI : I.Cancelable) {P Q V R : Fin n} (F : E13Facts U P Q V R)
    (Y : Finset (Fin m)) (h2' : I.v V (I.graph.Eij V Q ∪ U.b P V ∪ U.b R V) ≤ I.v V (U.a V P))
    (h23 : I.v Q (I.graph.Eij V Q ∪ U.b P Q ∪ U.b R Q) ≤ I.v Q (U.a Q P)) :
    IsCompleteEFX I.v (c23 I.graph U.a U.b P Q V R Y) := by
  have hd := F.hd
  have hPQ := hd.PQ; have hPV := hd.PV; have hPR := hd.PR
  have hQV := hd.QV; have hQR := hd.QR; have hVR := hd.VR
  have hQP := hPQ.symm; have hVP := hPV.symm; have hRP := hPR.symm
  have hVQ := hQV.symm; have hRQ := hQR.symm; have hRV := hVR.symm

  have q1 := q1_of hI F
  have e8' := e8'_of hI F
  have rD3 := rD3_of hI F
  apply completeEFX_mk4 hd
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ab U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_full I.graph (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact cov_ba U (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto) (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
  · exact noSE_mono_left (U.feasible Q P).2 (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · exact noSE_mono_left (U.feasible V P).2 (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (U.a_ge_b P R).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact ((obs21_3 hI (b_ij_le_b_ji U Q P) le_rfl le_rfl (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV])) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))).trans h23
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U Q R).trans F.qQR
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact ((obs21_3 hI (b_ij_le_b_ji U V P) le_rfl le_rfl (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV])) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))).trans h2'
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact (a_ji_le U V R).trans F.vVR
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact ((mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)).trans (rD3.trans e8'.le)).trans (mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto))
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)
  · apply noSE_of_inter_le
    simp only [Finset.union_inter_distrib_right, a_inter_left U, a_inter_right U, b_inter_left U, b_inter_right U, E_inter_left, E_inter_right, a_inter_other U, b_inter_other U, E_inter_other, ne_eq, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV, not_false_eq_true, Finset.union_empty, Finset.empty_union]
    exact mono' (Finset.empty_subset _)

end Cases
/-! ## The program -/

section Program

/-- One step of `MinimalGreater_q(S, T)` with `T = a_{q,p}`: query `v_q(T)` and `v_q(S \ g)` for
all `g ∈ S`, and remove the first good `g` with `S \ g ≻_q T` (if any). -/
noncomputable def mgStep (a : Fin n → Fin n → Finset (Fin m)) (P Q : Fin n) (S : Finset (Fin m)) :
    OracleProg n m (Option (Finset (Fin m))) :=
  OracleProg.bind (OracleProg.ask ((Q, a Q P) :: S.toList.map (fun g => (Q, S.erase g))))
    (fun w => OracleProg.ret ((S.toList.find? (fun g => decide (w Q (a Q P) < w Q (S.erase g)))).map
      (fun g => S.erase g)))

/-- `MinimalGreater_q(E_{v,q}, a_{q,p})`, computed by at most `m + 1` steps. -/
noncomputable def mgProg (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (P Q V : Fin n) :
    OracleProg n m (Finset (Fin m)) :=
  OracleProg.loop (mgStep a P Q) (m + 1) (Γ.Eij V Q)

/-- Try the candidates in order; return the first one that is a complete EFX allocation. -/
noncomputable def pickFirst : List (Alloc n m) → OracleProg n m (Alloc n m)
  | [] => OracleProg.ret (fun _ => ∅)
  | c :: cs => OracleProg.bind (verifyEFX c) (fun ok => if ok then OracleProg.ret c else pickFirst cs)

lemma pickFirst_spec (v : Fin n → Finset (Fin m) → ℝ) :
    ∀ (L : List (Alloc n m)), (∃ c ∈ L, IsCompleteEFX v c) →
      IsCompleteEFX v ((pickFirst L).eval v) ∧ (pickFirst L).queries v ≤ L.length * (n + n * (n * m))
  | [], h => by simp at h
  | c :: cs, h => by
    simp only [pickFirst, OracleProg.eval_bind, OracleProg.queries_bind, eval_verifyEFX,
      queries_verifyEFX, List.length_cons]
    by_cases hc : IsCompleteEFX v c
    · have hdec : decide (IsCompleteEFX v c) = true := decide_eq_true hc
      simp only [hdec, if_true, OracleProg.eval_ret, OracleProg.queries_ret, add_zero]
      exact ⟨hc, Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩
    · have hdec : decide (IsCompleteEFX v c) = false := decide_eq_false hc
      simp only [hdec, Bool.false_eq_true, if_false]
      have h' : ∃ c' ∈ cs, IsCompleteEFX v c' := by
        obtain ⟨c', hc', hgood⟩ := h
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact absurd hgood hc
        · exact ⟨c', hc', hgood⟩
      obtain ⟨h1, h2⟩ := pickFirst_spec v cs h'
      refine ⟨h1, ?_⟩
      rw [Nat.add_mul, one_mul]; omega

/-- The program of Lemma E.13 for the agents `P, Q, V, R`. -/
noncomputable def e13Prog (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (P Q V R : Fin n) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (mgProg Γ a P Q V) (fun Y =>
    pickFirst [c11 Γ a b P Q V R Y, c12 Γ a b P Q V R Y, c21 Γ a b P Q V R Y,
      c22 Γ a b P Q V R Y, c23 Γ a b P Q V R Y])

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma mgStep_spec (P Q : Fin n) (S : Finset (Fin m)) :
    (∀ S', (mgStep U.a P Q S).eval I.v = some S' →
        MinimalGreaterStep (I.v Q) (U.a Q P) S S') ∧
      ((mgStep U.a P Q S).eval I.v = none → ∀ g ∈ S, ¬ I.v Q (U.a Q P) < I.v Q (S.erase g)) ∧
      (mgStep U.a P Q S).queries I.v ≤ m + 1 := by
  have hT : OracleProg.restrictTo ((Q, U.a Q P) :: S.toList.map (fun g => (Q, S.erase g))) I.v Q (U.a Q P) = I.v Q (U.a Q P) :=
    OracleProg.restrictTo_of_mem (by simp)
  have hE : ∀ g ∈ S, OracleProg.restrictTo ((Q, U.a Q P) :: S.toList.map (fun g => (Q, S.erase g))) I.v Q (S.erase g) = I.v Q (S.erase g) := by
    intro g hg
    exact OracleProg.restrictTo_of_mem (by
      simp only [List.mem_cons, List.mem_map, Finset.mem_toList]
      exact Or.inr ⟨g, hg, rfl⟩)
  simp only [mgStep, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret,
    OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.queries_ret]
  refine ⟨?_, ?_, ?_⟩
  · intro S' hS'
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hS'
    have hmem : g ∈ S := Finset.mem_toList.1 (List.mem_of_find?_eq_some hg)
    have hp := List.find?_some hg
    simp only [decide_eq_true_eq, hT, hE g hmem] at hp
    exact ⟨g, hmem, hp, rfl⟩
  · intro hnone g hg
    have h0 := Option.map_eq_none_iff.1 hnone
    rw [List.find?_eq_none] at h0
    have := h0 g (Finset.mem_toList.2 hg)
    simpa [hT, hE g hg] using this
  · have : S.card ≤ m := by simpa using Finset.card_le_univ S
    simp; omega

lemma mgProg_spec (P Q V : Fin n) :
    IsMinimalGreater (I.v Q) (I.graph.Eij V Q) (U.a Q P) ((mgProg I.graph U.a P Q V).eval I.v) ∧
      (mgProg I.graph U.a P Q V).queries I.v ≤ (m + 1) * (m + 1) := by
  have h := OracleProg.loop_spec I.v (mgStep U.a P Q) (fun _ => True)
    (fun S => ∀ g ∈ S, ¬ I.v Q (U.a Q P) < I.v Q (S.erase g))
    (MinimalGreaterStep (I.v Q) (U.a Q P)) (m + 1)
    (fun S _ S' hS' => ⟨(mgStep_spec U P Q S).1 S' hS', trivial⟩)
    (fun S _ hn => (mgStep_spec U P Q S).2.1 hn)
    (fun S _ => (mgStep_spec U P Q S).2.2) (m + 1) (I.graph.Eij V Q) trivial (by
      intro f len hf0 hf
      have hcard : ∀ i, i ≤ len → (f i).card + i = (f 0).card := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ih =>
          intro hi
          obtain ⟨g, hg, _, he⟩ := hf i (by omega)
          rw [he, Finset.card_erase_of_mem hg]
          have := ih (by omega)
          have hpos : 0 < (f i).card := Finset.card_pos.2 ⟨g, hg⟩
          omega
      have h1 := hcard len le_rfl
      have h2 : (f 0).card ≤ m := by simpa using Finset.card_le_univ (f 0)
      omega)
  obtain ⟨_, hdone, hreach, hq⟩ := h
  exact ⟨⟨hreach, hdone⟩, hq⟩

end Program

section Main

lemma e13_four : PolyTimeEFXFrom4 (fun n m I U _ P Q V R => E13Facts U P Q V R) := by
  refine ⟨fun n m Γ a b _ P Q V R => e13Prog Γ a b P Q V R,
    (Polynomial.X + 1) ^ 2 + 5 * (Polynomial.X + Polynomial.X ^ 3), ?_⟩
  intro n m I U X P Q V R hI F
  obtain ⟨hY, hYq⟩ := mgProg_spec U P Q V
  set Y := (mgProg I.graph U.a P Q V).eval I.v
  have hex : ∃ c ∈ [c11 I.graph U.a U.b P Q V R Y, c12 I.graph U.a U.b P Q V R Y,
      c21 I.graph U.a U.b P Q V R Y, c22 I.graph U.a U.b P Q V R Y,
      c23 I.graph U.a U.b P Q V R Y], IsCompleteEFX I.v c := by
    by_cases h1 : I.v Q (U.a Q P) < I.v Q (I.graph.Eij V Q)
    · by_cases h11 : I.v V Y ≤ I.v V (U.a V P ∪ (I.graph.Eij V Q \ Y) ∪ U.a V R)
      · exact ⟨_, by simp, c11_good U hI F Y hY h1 h11⟩
      · exact ⟨_, by simp, c12_good U hI F Y hY h1 (not_le.1 h11)⟩
    · have h2 := not_lt.1 h1
      by_cases h21 : I.v V (U.a V P) < I.v V (I.graph.Eij V Q ∪ U.b P V ∪ U.b R V)
      · exact ⟨_, by simp, c21_good U hI F Y h2 h21⟩
      · have h2' := not_lt.1 h21
        by_cases h22 : I.v Q (U.a Q P) < I.v Q (I.graph.Eij V Q ∪ U.b P Q ∪ U.b R Q)
        · exact ⟨_, by simp, c22_good U hI F Y h2' h22⟩
        · exact ⟨_, by simp, c23_good U hI F Y h2' (not_lt.1 h22)⟩
  obtain ⟨hgood, hq⟩ := pickFirst_spec I.v _ hex
  refine ⟨by simpa [e13Prog] using hgood, ?_⟩
  simp only [e13Prog, OracleProg.queries_bind]
  rw [show (mgProg I.graph U.a P Q V).eval I.v = Y from rfl]
  simp only [List.length_cons, List.length_nil] at hq
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat]
  have hm : (m + 1) * (m + 1) ≤ (n + m + 1) ^ 2 := by nlinarith
  have hn : n * (n * m) ≤ (n + m) ^ 3 := by
    calc n * (n * m) ≤ (n + m) * ((n + m) * (n + m)) := by gcongr <;> omega
      _ = (n + m) ^ 3 := by ring
  have : (pickFirst [c11 I.graph U.a U.b P Q V R Y, c12 I.graph U.a U.b P Q V R Y,
      c21 I.graph U.a U.b P Q V R Y, c22 I.graph U.a U.b P Q V R Y,
      c23 I.graph U.a U.b P Q V R Y]).queries I.v ≤ 5 * (n + m + (n + m) ^ 3) := by
    have : (0 + 1 + 1 + 1 + 1 + 1) * (n + n * (n * m)) ≤ 5 * (n + m + (n + m) ^ 3) := by
      nlinarith
    omega
  omega

end Main

/-! ## Extracting the facts from the hypotheses of Lemma E.13 -/

section Extract

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma inter_eq_empty_of_sub {B C : Finset (Fin m)} {x y x' y' : Fin n} (hB : B ⊆ I.graph.Eij x y)
    (hC : C ⊆ I.graph.Eij x' y') (hne : s(x, y) ≠ s(x', y')) : B ∩ C = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.1 (disj_of_sub I.graph hB hC hne)

lemma e13_facts_of (hI : I.Cancelable) (X : Alloc n m) (hD : InMainCaseD U X) (p : Fin n)
    (q : Fin (1 + 1) → Fin n) (r : Fin 1 → Fin n) (hS : CaseDSetup U X p 1 q 1 r)
    (hE1 : CaseDE1Prop U X p 1 q) (hE5 : CaseDE5Prop U X p 1 q 1 r)
    (hE8 : CaseDE8Ineq U X p 1 q 1 r) :
    E13Facts U p (q (Fin.last 1)) (q 0) (r 0) := by
  obtain ⟨hqinj, _, hqp, hrp, hqr, hcov, hres, hmono, _⟩ := hS
  set P := p with hPdef
  set Q := q (Fin.last 1) with hQdef
  set V := q 0 with hVdef
  set R := r 0 with hRdef
  have hPQ : P ≠ Q := (hqp _).symm
  have hPV : P ≠ V := (hqp _).symm
  have hPR : P ≠ R := (hrp _).symm
  have hQV : Q ≠ V := fun e => absurd (hqinj e) (by decide)
  have hQR : Q ≠ R := hqr _ _
  have hVR : V ≠ R := hqr _ _
  have hQP := hPQ.symm; have hVP := hPV.symm; have hRP := hPR.symm
  have hVQ := hQV.symm; have hRQ := hQR.symm; have hRV := hVR.symm
  have hd : Distinct4 P Q V R := by
    refine ⟨hPQ, hPV, hPR, hQV, hQR, hVR, fun x => ?_⟩
    rcases hcov x with h | ⟨i, h⟩ | ⟨j, h⟩
    · exact Or.inl h
    · fin_cases i
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    · fin_cases j
      exact Or.inr (Or.inr (Or.inr h))
  have hbasic := hD.1.1.1.2.2.2
  have hresPQ : Resents U X P Q := (hres P Q).2 ⟨rfl, Fin.last 1, rfl⟩
  have hresPV : Resents U X P V := (hres P V).2 ⟨rfl, 0, rfl⟩
  have hXQ : X Q = U.a Q P := hbasic P Q hresPQ
  have hXV : X V = U.a V P := hbasic P V hresPV
  have hRnr : ¬ IsResented U X R := by
    rintro ⟨u, hu⟩
    obtain ⟨_, i, hi⟩ := (hres u R).1 hu
    exact hqr i 0 hi.symm
  have hXR : X R = U.a R Q := hE5.1 R hRnr hRP
  -- agents other than `p` resent nobody
  have nores : ∀ x y, x ≠ P → x ≠ y → I.v x (U.a x y) ≤ I.v x (X x) := by
    intro x y hx hxy
    by_contra hlt
    exact hx ((hres x y).1 ⟨hxy, not_le.1 hlt⟩).1
  have hPnR : ¬ Resents U X P R := by
    intro h
    obtain ⟨_, i, hi⟩ := (hres P R).1 h
    exact hqr i 0 hi.symm
  have hpPR : I.v P (U.a P R) ≤ I.v P (U.a P Q) := by
    have h1 : I.v P (U.a P R) ≤ I.v P (X P) := by
      by_contra hlt
      exact hPnR ⟨hPR, not_le.1 hlt⟩
    exact h1.trans hresPQ.2.le
  -- E8 with `d = ℓ = 1`
  have e8 : I.v R (U.b Q R ∪ U.a R P ∪ U.a R V) < I.v R (U.a R Q ∪ U.b P R ∪ U.b V R) := by
    have hb1 : ∀ f : Fin 1 → Finset (Fin m), (Finset.univ : Finset (Fin 1)).biUnion f = f 0 := by
      intro f; ext g; simp [Fin.exists_fin_one]
    have := hE8 0 rfl
    rw [hb1, hb1] at this
    exact this
  -- `a_{r,q} ≠ ∅`
  have harq : (U.a R Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.empty_union] at e8
    have h1 : I.v R (U.b P R ∪ U.b V R) ≤ I.v R (U.a R P ∪ U.a R V) :=
      obs21 hI (b_ji_le U R P) (b_ji_le U R V) (by (try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]); (try constructorm* _ ∧ _); all_goals first | exact U.disjoint _ _ | exact (U.disjoint _ _).symm | exact Finset.disjoint_sdiff | exact Finset.sdiff_disjoint | exact disj_of_sub I.graph (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by first | exact a_sub U _ _ | exact b_sub U _ _ | exact hYsub | exact Finset.sdiff_subset | exact subset_refl _) (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV]))
    have h2 : I.v R (U.a R P ∪ U.a R V) ≤ I.v R (U.b Q R ∪ U.a R P ∪ U.a R V) := mono' (by intro g hg; (try simp only [Finset.mem_union] at hg); (try simp only [Finset.mem_union]); tauto)
    linarith
  -- `a_{q,v} ∪ b_{r,q} ⊆ A_q(X)`
  have hA1 : U.a Q V ⊆ Aset U X Q := by
    intro g hg
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨V, ?_, hg⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hVQ, ?_, ?_⟩
    · rw [hXQ]; exact inter_eq_empty_of_sub (a_sub U Q P) (subset_refl _)
        (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV])
    · rw [hXV]; exact inter_eq_empty_of_sub (a_sub U V P) (subset_refl _)
        (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV])
  have hA2 : U.b R Q ⊆ Aset U X Q := by
    intro g hg
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨R, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hRQ, ?_, ?_⟩
      · rw [hXQ]; exact inter_eq_empty_of_sub (a_sub U Q P) (subset_refl _)
          (by simp [Sym2.eq_iff, hPQ, hQP, hPV, hVP, hPR, hRP, hQV, hVQ, hQR, hRQ, hVR, hRV])
      · rw [hXR, Eij_comm, Finset.inter_eq_left.2 (a_sub U R Q)]; exact harq
    · rw [Finset.mem_sdiff, hXR]
      refine ⟨Eij_comm I.graph R Q ▸ b_sub U R Q hg, ?_⟩
      intro ha
      exact Finset.disjoint_left.1 (U.disjoint R Q) ha hg
  have e1 : I.v Q (U.b P Q ∪ U.a Q V ∪ U.b R Q) ≤ I.v Q (U.a Q P) := by
    refine le_trans (mono' ?_) (hE1 (Fin.last 1) (by simp))
    intro g hg
    simp only [Finset.mem_union] at hg ⊢
    rcases hg with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (hA1 h)
    · exact Or.inr (hA2 h)
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_, hpPR, e1, e8⟩
  · rw [← hXR]; exact nores R P hRP hRP
  · rw [← hXR]; exact nores R V hRP hRV
  · rw [← hXQ]; exact nores Q V hQP hQV
  · rw [← hXQ]; exact nores Q R hQP hQR
  · rw [← hXV]; exact nores V R hVP hVR
  · exact hmono (show (0 : Fin (1 + 1)) ≤ Fin.last 1 by decide)

end Extract

end EFXMultigraph.PKG_EF

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          d = 1 ∧ l = 1 ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ CaseDE8Ineq U X p d q l r := by
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists PKG_EF.e13_four) ?_
  intro n m I U X hI h
  obtain ⟨hD, p, d, q, l, r, hS, rfl, rfl, hE1, hE5, _, hE8⟩ := h
  exact ⟨_, _, _, _, PKG_EF.e13_facts_of U hI X hD p q r hS hE1 hE5 hE8⟩
