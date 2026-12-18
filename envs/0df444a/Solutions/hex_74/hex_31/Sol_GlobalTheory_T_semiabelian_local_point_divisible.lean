-- Prove2me | solution 1 for GlobalTheory.T.semiabelian_local_point_divisible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:21:23.922928+00:00
-- url     : https://prove2.me/submissions/439ec63e-0fae-4264-b20b-46c213e3106c

import Mathlib
import Definitions.hex_18.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLocalPointDivisible
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLocalPointDivisibleStatement
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_EmbSpan_exists_pow_eq
import Theorems.hex_e5.hex_9f.Thm_GlobalTheory_GoodPoint_exists_pow_eq
import Theorems.hex_de.hex_88.Thm_GlobalTheory_GroupBplus_Aff_Divis_exists_pow_eq
import Theorems.hex_2d.hex_7d.Thm_GlobalTheory_PerfdCompletion_exists_pow_eq
import Theorems.hex_62.hex_77.Thm_GlobalTheory_SecPow_exists_pow_eq
import Theorems.hex_38.hex_5d.Thm_GlobalTheory_SerreLemma_exists_pow_eq
import Theorems.hex_7c.hex_93.Thm_GlobalTheory_TorusExt_exists_pow_eq
import Theorems.hex_26.hex_3e.Thm_GlobalTheory_ValuesTorsion_exists_pow_eq
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (q : PrimeSpectrum R) (x : SpAlg R (Localization.AtPrime q.asIdeal) ⟶ G) (m : ℕ), m ≠ 0 → ∃ y, y ^ m = x := by
  first | exact @GlobalTheory.GroupBplus.Aff.Divis.exists_pow_eq | exact GlobalTheory.GroupBplus.Aff.Divis.exists_pow_eq | (intros; apply GlobalTheory.GroupBplus.Aff.Divis.exists_pow_eq <;> assumption)
end _root_.GlobalTheory.T
