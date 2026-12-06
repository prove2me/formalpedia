-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.exists_generic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:29.27152+00:00
-- url     : https://prove2.me/submissions/85e23101-bfbc-43ec-84c3-42e22b165317

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_35.hex_24.Thm_GlobalTheory_IntTerm_Term_Rep_G_eq
import Theorems.hex_3f.hex_80.Thm_GlobalTheory_IntTerm_Term_Rep_generic_iff
import Theorems.hex_4c.hex_78.Thm_GlobalTheory_IntTerm_Term_exists_rep
import Theorems.hex_d5.hex_2e.Thm_GlobalTheory_IntTerm_defLat_eq_pairLat
import Theorems.hex_4e.hex_83.Thm_GlobalTheory_SgGlob_Iota_indep_of_Gq_ne_zero
import Theorems.hex_b2.hex_e4.Thm_GlobalTheory_SgGlob_Iota_primIn_frameLat
import Theorems.hex_93.hex_32.Thm_GlobalTheory_SgGlob_one_mem_UO
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
open GlobalTheory.IntTerm.Term
variable (t : Term σ J T' g P)
variable {t}
variable (t)
theorem solution (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermU σ J) (hg : g ≠ 0)
    {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (h : ((Λ, P, A) : Tri E n r) ∈ GenConf σ J T T' g Z)
    (hG : Gq σ T T' Z ≠ 0) : ∃ t : Term σ J T' g P, t.Rep Λ A ∧ t.generic ∧ t.G = Gq σ T T' Z := by
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  subst h4
  obtain ⟨k1, k2⟩ := Iota.primIn_frameLat (Nat.cast_ne_zero.2 hg) h5
    (Iota.indep_of_Gq_ne_zero hσ hJ.1 ⟨h2, h3, rfl⟩ hG)
  have hc : Cong g Λ (P * (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) E)) A := by
    rw [Matrix.mul_one]; exact le_sup_right.trans h5.1
  obtain ⟨t, ht⟩ := exists_rep hJ.2 h2 ⟨h1, k1⟩ ⟨⟨h3, k2⟩, 1, one_mem_UO, hc⟩
  refine ⟨t, ht, (ht.generic_iff hJ.2 h2 ⟨h1, k1⟩).2 ⟨hG, ?_⟩, ht.G_eq h2⟩
  rwa [defLat_eq_pairLat hg k1 one_mem_UO hc, Matrix.mul_one]
