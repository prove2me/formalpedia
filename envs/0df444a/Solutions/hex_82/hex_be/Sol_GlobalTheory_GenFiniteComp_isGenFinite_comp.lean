-- Prove2me | solution 1 for GlobalTheory.GenFiniteComp.isGenFinite_comp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:41.077617+00:00
-- url     : https://prove2.me/submissions/26639322-efae-493e-a72c-900b55c52476

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Theorems.hex_e4.hex_b0.Thm_GlobalTheory_GenFiniteComp_apply_genericPoint
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_GenFiniteComp_finrank_comp
import Theorems.hex_f3.hex_d6.Thm_GlobalTheory_GenFiniteComp_isField_stalk_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenFiniteComp
theorem solution : ∀ (T'' T' T : Scheme.{0}) [IsIntegral T''] [IsIntegral T'] [IsIntegral T] (ρ' : T'' ⟶ T') (ρ : T' ⟶ T) (d' d : ℕ), IsGenFinite ρ' d' → IsGenFinite ρ d → IsGenFinite (ρ' ≫ ρ) (d' * d) := by
  intro T'' T' T _ _ _ ρ' ρ d' d h' h
  have := h'.isDominant
  have := h.isDominant
  refine ⟨inferInstance, Nat.mul_pos h'.pos h.pos, ?_⟩
  have e' := h'.finrank_eq
  have e := h.finrank_eq
  have hF₁ : IsField (T.presheaf.stalk (ρ (ρ' (genericPoint T'')))) := by
    rw [apply_genericPoint ρ']
    exact isField_stalk_apply ρ
  have key := finrank_comp (ρ.stalkMap (ρ' (genericPoint T''))) (ρ'.stalkMap (genericPoint T''))
    hF₁ (isField_stalk_apply ρ')
  rw [Scheme.Hom.stalkMap_comp]
  refine key.trans ?_
  rw [e', mul_comm]
  congr 1
  rw [← e]
  rw [apply_genericPoint ρ']
