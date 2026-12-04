-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvBasis_cmp_Qpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:28.360501+00:00
-- url     : https://prove2.me/submissions/5e75a27e-b926-4bf4-bd54-640b1a780fd3

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_a2.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisPhi
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Theorems.hex_25.hex_a0.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_smul_const
import Theorems.hex_03.hex_23.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_Q_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {w : W.DD T} (hw : w ∈ W.N T) (k : ℕ) (h : W.Q ^ k • w ∈ W.N T) :
    W.cmp T ⟨W.Q ^ k • w, h⟩ = ((PD.p : ℕ) : LL) ^ k • W.cmp T ⟨w, hw⟩ := by
  rw [lvBasis_cmp_smul_const hw _ (((PD.p : ℕ) : O) ^ k)
    (fun j => by rw [Pi.pow_apply, map_pow, lvBasis_Q_const]) h, map_pow, map_natCast]
end Formalism.MainNotions.N.Ln03.Pf
