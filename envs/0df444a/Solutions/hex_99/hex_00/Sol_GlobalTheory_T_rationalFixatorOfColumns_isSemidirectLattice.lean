-- Prove2me | solution 1 for GlobalTheory.T.rationalFixatorOfColumns_isSemidirectLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:53:59.553281+00:00
-- url     : https://prove2.me/submissions/e89ee269-0c3a-4d57-8dc3-0ece20be1acd

import Mathlib
import Definitions.hex_73.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFixatorOfColumnsIsSemidirectLattice
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_37.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFixatorOfColumnsIsSemidirectLatticeStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_0b.hex_7c.Thm_GlobalTheory_SphEis_semiLat_fixG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (j m : ℕ) (C D : Matrix (Fin n) (Fin j) E) (Z : Matrix (Fin n) (Fin m) E) (J₀ : Matrix (Fin m) (Fin m) E), Fr σ J C D Z J₀ → ∃ (ν : Measure (unipRad σ J C)) (π : Measure (fixG σ J C ⊓ fixG σ J D : Subgroup (GAd σ J))) (DN : Set (unipRad σ J C)) (DM : Set (fixG σ J C ⊓ fixG σ J D : Subgroup (GAd σ J))), SemiLat (unipRad σ J C) (fixG σ J C ⊓ fixG σ J D : Subgroup (GAd σ J)) (ratPts σ J ⊓ fixG σ J C) ν π DN DM := by
  first | exact @GlobalTheory.SphEis.semiLat_fixG | exact GlobalTheory.SphEis.semiLat_fixG | (intros; apply GlobalTheory.SphEis.semiLat_fixG <;> assumption)
end _root_.GlobalTheory.T
