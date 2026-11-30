-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff_____587405cd7722
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:38:10.866834+00:00
-- url     : https://prove2.me/submissions/da898192-211e-48f4-bb78-a6bc7504d77c

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_a5.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfCoeff
import Theorems.hex_a4.hex_bb.Thm_Formalism_MainNotions_N_Ln03_Pf_pfCoeff_uniq
import Theorems.hex_c3.hex_d1.Thm_Formalism_MainNotions_N_Ln03_Pf_pfCoeff_sw_sw
import Theorems.hex_d0.hex_94.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff___alg_5d9a3bb8212c
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (i : ZMod n) (x : W.EE) : pfCoeff_σ W i (pfCoeff_σ W i x) = x := by
  have h := pfCoeff_uniq ((pfCoeff_σ W i).comp (pfCoeff_σ W i)) (RingHom.id W.EE) fun a => by
    change pfCoeff_σ W i (pfCoeff_σ W i (algebraMap (LetA O n) W.EE a)) = algebraMap (LetA O n) W.EE a
    rw [pfCoeff_σ_alg, pfCoeff_σ_alg, pfCoeff_sw_sw]
  exact DFunLike.congr_fun h x
end Formalism.MainNotions.N.Ln03.Pf
