-- Prove2me | solution 1 for UpperTheory.GalN.Win.iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:25:35.733665+00:00
-- url     : https://prove2.me/submissions/e07b82d9-b61e-4187-bdff-e4dc356161b0

import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNorm
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSum
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Definitions.hex_ce.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_84.hex_b7.Thm_GlobalTheory_WeilDeligne_map_absSpace_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.GalN
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
namespace UpperTheory.GalN
namespace Win
theorem _root_.solution {a : WDRep h V} {b : WDRep h V'} {S : Set ℝ} (e : a.Iso b) (hb : Win b S) : Win a S := by
  obtain ⟨e, e1, e2⟩ := e
  intro χ h0 r v hv hr hv0
  refine hb χ (fun u hu => ?_) r (e v) (fun s => by rw [← e1, hv s, map_smul])
    (map_absSpace_le e.toLinearMap (fun x => e1 _ x) r ⟨v, hr, rfl⟩) (e.map_ne_zero_iff.2 hv0)
  obtain ⟨u, rfl⟩ := e.surjective u
  rw [← e2, h0 u fun s => e.injective (by rw [e1, hu s, map_smul]), map_zero]
end Win
end UpperTheory.GalN
