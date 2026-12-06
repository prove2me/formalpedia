-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalParam.triv_mk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:46:12.059842+00:00
-- url     : https://prove2.me/submissions/63e83d2e-9e9d-4de7-b332-802d1ecf5bd2

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Theorems.hex_e2.hex_e1.Thm_GlobalTheory_CompanionTheory_LocalParam_eq_one_of_charpoly
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.CompanionTheory.LocalParam
theorem _root_.solution {n : ℕ} (b : WDRep h (Fin n → ℂ)) (g : ↥(Weil h)) :
    Triv (WD.mk b) g ↔ b.ρ g = 1 := by
  constructor
  · intro hg
    refine eq_one_of_charpoly _ (b.semisimple g) (WD.lpDim (WD.mk b)) ?_
    rw [← WD.charPol_mk]; exact hg
  · intro hg
    unfold Triv
    rw [WD.charPol_mk, hg, LinearMap.charpoly_one, WD.lpDim_mk]
end GlobalTheory.CompanionTheory.LocalParam
