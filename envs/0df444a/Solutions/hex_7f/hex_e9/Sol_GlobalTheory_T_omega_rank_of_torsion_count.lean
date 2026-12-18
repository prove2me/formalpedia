-- Prove2me | solution 1 for GlobalTheory.T.omega_rank_of_torsion_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:21:28.249028+00:00
-- url     : https://prove2.me/submissions/82dd5855-4922-4440-87ac-3bd594c19836

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRankOfTorsionCount
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_04.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRankOfTorsionCountStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_1d.hex_83.Thm_GlobalTheory_OmegaRankGen_finrank_omega
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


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
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → IsProper (pullback.snd G.hom (spMap (algebraMap R K))) → ∀ (p g : ℕ), p.Prime → Nat.card (Tors G p K) = p ^ (2 * g) → ∀ (k : Type) [Field k] [Algebra R k], Module.finrank k (k ⊗[R] Pdiv.omega G) = g := by
  first | exact @GlobalTheory.OmegaRankGen.finrank_omega | exact GlobalTheory.OmegaRankGen.finrank_omega | (intros; apply GlobalTheory.OmegaRankGen.finrank_omega <;> assumption)
end _root_.GlobalTheory.T
