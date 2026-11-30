-- Prove2me | solution 1 for GlobalTheory.EtC.Psi.galC_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:49.223119+00:00
-- url     : https://prove2.me/submissions/0003450e-0249-44b7-bcb0-51e35091636d

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsContinuousForgetForget
import Definitions.hex_b3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullPreservesFiniteLimits
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_1c.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullHXApply
import Definitions.hex_5e.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsLocalRingIntegralClosure
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Psi
open GlobalTheory.EtC.Rel
variable (R : Type) [CommRing R]
variable {O : Type} [CommRing O] [HenselianLocalRing O] {K : Type} [Field K] [Algebra O K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra O Ω] [IsScalarTower O K Ω]
  {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O))
namespace GlobalTheory.EtC.Psi
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) (σ : Ω ≃ₐ[K] Ω) :
    (pullC R (galSpMap p σ)).map (nbCMap R (iSp Ω p) (jGen K Ω p) φ) ≫ galC R p G σ =
      galC R p F σ ≫ nbCMap R (iSp Ω p) (jGen K Ω p) φ :=
  (NatTrans.mapHomologicalComplex (transFlat R (bcSq (galSpMap_i p σ)).hom (galGen_j p σ)) _).naturality
    (resMap R φ)
end GlobalTheory.EtC.Psi
