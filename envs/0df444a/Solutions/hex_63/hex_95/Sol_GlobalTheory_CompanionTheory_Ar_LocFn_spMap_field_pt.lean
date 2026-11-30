-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.spMap_field_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:10:07.372692+00:00
-- url     : https://prove2.me/submissions/5a175f33-69ee-422d-bed9-b048a1e48a9b

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_d4.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectors
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_bc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStableEigenTangentsStatement
import Definitions.hex_6e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExteriorCoeffRatioRegularStatement
import Definitions.hex_17.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullbackStatement
import Definitions.hex_9a.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFramesInvertibleChangeStatement
import Definitions.hex_87.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorsSpreadFromStalkStatement
import Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenAtComponentStalkStatement
import Definitions.hex_66.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompatStatement
import Definitions.hex_07.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalPointSpecializesComponentStatement
import Definitions.hex_8d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionExteriorValueStatement
import Definitions.hex_e1.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRing
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.LocFn
theorem _root_.solution {S F : Type} [CommRing S] [Field F] (ψ : S →+* F) (t : Sp F) :
    (spMap ψ) t = (⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩ : PrimeSpectrum S) := by
  refine PrimeSpectrum.ext ?_
  change Ideal.comap ψ (t : PrimeSpectrum F).asIdeal = RingHom.ker ψ
  haveI := PrimeSpectrum.isPrime (t : PrimeSpectrum F)
  rw [Ideal.eq_bot_of_prime (t : PrimeSpectrum F).asIdeal]
  rfl
end GlobalTheory.CompanionTheory.Ar.LocFn
