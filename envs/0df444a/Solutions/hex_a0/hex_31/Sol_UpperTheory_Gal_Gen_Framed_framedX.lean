-- Prove2me | solution 1 for UpperTheory.Gal.Gen.Framed.framedX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:16:52.61588+00:00
-- url     : https://prove2.me/submissions/78a99f9d-be6e-4edd-9817-bb4906a15d06

import Definitions.hex_ac.hex_70.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StGlob
import Definitions.hex_81.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenTyL
import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Gen
open GlobalTheory.CongW (IntMat wtSize HasTypeVec IsIntegralOpW)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace UpperTheory.Gal.Gen
namespace Framed
theorem _root_.solution {l : ℕ} [Fact l.Prime] {ι : Qbar l ≃+* ℂ} {W : Wt E a} {J : Type} {t : J → (UA E a →₀ ℂ)}
    (h : Framed ι W t) : FramedX ι W t := by
  obtain ⟨d, b, h⟩ := h
  exact ⟨Fin d, b, h⟩
end Framed
end UpperTheory.Gal.Gen
