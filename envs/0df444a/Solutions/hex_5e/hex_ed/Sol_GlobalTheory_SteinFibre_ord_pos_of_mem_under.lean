-- Prove2me | solution 1 for GlobalTheory.SteinFibre.ord_pos_of_mem_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:20.229367+00:00
-- url     : https://prove2.me/submissions/2f982196-7695-45bb-b6ce-dcfb5aebdeff

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderPositiveAlongFibre
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_SteinFibre_mem_under_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre
namespace GlobalTheory.SteinFibre
theorem _root_.solution (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] (z : X)
    (t : Γ(X, ⊤)) (ht : t ∈ under z) (h0 : t ≠ 0) (hz : Order.coheight z = 1) :
    0 < Scheme.ord (algebraMap Γ(X, ⊤) X.functionField t) z := by
  set a := X.presheaf.germ ⊤ z trivial t with ha_def
  have ha : a ≠ 0 := fun h =>
    h0 (germ_injective_of_isIntegral X (U := ⊤) z trivial (h.trans (map_zero _).symm))
  have hna : ¬ IsUnit a := (mem_under_iff z t).1 ht
  have e : algebraMap Γ(X, ⊤) X.functionField t =
      algebraMap (X.presheaf.stalk z) X.functionField a := by
    letI : Algebra Γ(X, ⊤) (X.presheaf.stalk z) :=
      X.presheaf.algebra_section_stalk (⟨z, trivial⟩ : (⊤ : X.Opens))
    haveI := functionField_isScalarTower X ⊤ ⟨z, trivial⟩
    exact IsScalarTower.algebraMap_apply Γ(X, ⊤) (X.presheaf.stalk z) X.functionField t
  haveI : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  have hnz := mem_nonZeroDivisors_of_ne_zero ha
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Ring.ord_ne_top hnz)
  have hord : Scheme.ord (algebraMap Γ(X, ⊤) X.functionField t) z = n := by
    rw [e]
    refine (Scheme.ord_eq_iff hz ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha)).2 ?_
    exact (Ring.ordFrac_eq_ord _ ha).trans (Ring.ordMonoidWithZeroHom_eq_coe _ hnz hn.symm)
  rw [hord]
  have : Nontrivial (X.presheaf.stalk z ⧸ Ideal.span {a}) :=
    Ideal.Quotient.nontrivial_iff.2 (by rwa [ne_eq, Ideal.span_singleton_eq_top])
  have hpos : (0 : ℕ∞) < Ring.ord (X.presheaf.stalk z) a := by
    unfold Ring.ord
    exact Module.length_pos
  rw [← hn] at hpos
  have : 0 < n := by exact_mod_cast hpos
  exact_mod_cast this
end GlobalTheory.SteinFibre
