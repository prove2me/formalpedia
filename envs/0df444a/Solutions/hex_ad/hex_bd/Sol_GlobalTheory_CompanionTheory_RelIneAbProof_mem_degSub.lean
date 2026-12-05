-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelIneAbProof.mem_degSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:54:08.435401+00:00
-- url     : https://prove2.me/submissions/300e6ffd-3eb6-4b5a-8865-280be244e5f7

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ec.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationInequalityAbelian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open scoped commutatorElement
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelIneAbProof
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.CompanionTheory.RelIneAbProof
theorem _root_.solution {f : ℕ} {g : ↥(Weil h)} : g ∈ degSub h f ↔ (f : ℤ) ∣ deg g := by
  rw [degSub, MonoidHom.mem_ker]
  show Multiplicative.ofAdd ((deg g : ℤ) : ZMod f) = 1 ↔ _
  rw [ofAdd_eq_one]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
end GlobalTheory.CompanionTheory.RelIneAbProof
