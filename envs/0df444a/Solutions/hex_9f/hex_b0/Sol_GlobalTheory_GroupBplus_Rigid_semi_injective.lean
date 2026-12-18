-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Rigid.semi_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:19:14.770514+00:00
-- url     : https://prove2.me/submissions/d811f2d0-74b6-48a0-be90-d5d3fd41cd0e

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_4b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniqueness
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Rigid
variable {R S K A A' A₀ : Type} [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra S K] [Algebra R K]
  [IsScalarTower R S K] [CommRing A] [Bialgebra R A] [CommRing A'] [Bialgebra S A'] [CommRing A₀] [Bialgebra K A₀]
namespace GlobalTheory.GroupBplus.Rigid
theorem _root_.solution [Module.Flat S A'] (hK : Function.Injective (algebraMap S K)) (s : SemiBialgHom (algebraMap S K) A' A₀)
    (hs : Function.Injective s.liftBC) : Function.Injective s := fun a b h =>
  Algebra.TensorProduct.includeRight_injective (A := K) hK (hs (by
    change s.liftBC (1 ⊗ₜ a) = s.liftBC (1 ⊗ₜ b)
    rw [SemiBialgHom.liftBC_tmul, SemiBialgHom.liftBC_tmul, h]))
end GlobalTheory.GroupBplus.Rigid
