-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.WdRestrict.IsFSS.iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:16:06.628595+00:00
-- url     : https://prove2.me/submissions/4fca7ad5-a988-4ad1-9081-893c5e128183

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
import Theorems.hex_da.hex_3b.Thm_P2M_PositivityTheory_Pf1_CLGD_WdRestrict_IsFSS___eq_cb5e6de1b1b6
import Theorems.hex_fe.hex_bf.Thm_P2M_GlobalTheory_WeilDeligne_IsFrobSS___eq_3816617a1527


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open scoped Pointwise Topology
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.WdRestrict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
namespace PositivityTheory.Pf1.CLGD.WdRestrict
namespace IsFSS
theorem _root_.solution {ρ : Representation ℂ ↥(Weil h) W} {N : End ℂ W} {a b : WDRep h W}
    (ha : IsFSS ρ N a) (hb : IsFSS ρ N b) : a.Iso b := by
  have hρ := ha.ρ_eq hb
  obtain ⟨_, hNa, -⟩ := ha
  obtain ⟨_, hNb, -⟩ := hb
  exact ⟨LinearEquiv.refl ℂ W, fun σ v => by rw [hρ]; rfl, fun v => by rw [hNa, hNb]; rfl⟩
end IsFSS
end PositivityTheory.Pf1.CLGD.WdRestrict
