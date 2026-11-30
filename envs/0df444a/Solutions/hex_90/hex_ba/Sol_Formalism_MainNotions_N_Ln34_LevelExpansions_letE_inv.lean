-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.letE_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:37.071779+00:00
-- url     : https://prove2.me/submissions/0528c853-dc3d-438c-bda1-41ac284d9152

import Definitions.hex_65.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_TmulMkLMemInvLOfValAtMemFilC
import Definitions.hex_12.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_MixLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_42.hex_bc.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_letE_mul_self
import Theorems.hex_b4.hex_bf.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_letE_mem
import Theorems.hex_e8.hex_4e.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_tmul_mem_LamLA
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_68.hex_70.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf__LA_tmul_c2b332be8b96


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation TensorProduct
open Formalism.MainNotions.ElementDenominator PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution (T : LocLat G Qp LL O) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (π' Eπ : LetA O n)
    (h' : ℕ) (c : ZMod n) (hE : Eπ ∈ W.AΔ) (z : LcQ W T π' c) :
    algebraMap (LetA O n) W.EE (letE c) ⊗ₜ z ∈ InvL W T Pt π' Eπ h' c ⊤ := by
  refine Submodule.mem_inf.2 ⟨tmul_mem_LamLA W T π' Eπ h' c (a := letE c * Eπ ^ h')
    (W.AΔ.mul_mem (letE_mem W c) (W.AΔ.pow_mem hE _))
    (by rw [← mul_assoc, CrystallineExponents.letE_mul_self]) (by rw [← map_mul, mul_comm]) z, ?_⟩
  rw [Submodule.mem_comap, LinearMap.sub_apply, ModelFPf.γLA_tmul,
    show W.γE W.gamK (algebraMap (LetA O n) W.EE (letE c)) =
      algebraMap (LetA O n) W.EE (W.γA W.gamK (letE c)) from W.γE_ext _ _, Formalism.MainNotions.LiftingTheory.wmap_γA_letE,
    LinearMap.id_apply, sub_self]
  exact Submodule.zero_mem _
end Formalism.MainNotions.N.Ln34.LevelExpansions
