-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___smul_a9a61445bdd0
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:44:27.188037+00:00
-- url     : https://prove2.me/submissions/7ee54b23-08e0-4c5e-b49c-95744c84fb7d

import Definitions.hex_03.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvExp
import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
theorem _root_.solution (s : ℕ) (D : Type) [AddCommGroup D] [Module LL D] (f : KsW W s)
    (z : KsW W s ⊗[LL] D) (ζ : Rs LL PD.p s) :
    Pf_LvExp_Φ W s D (f • z) ζ = f ζ • Pf_LvExp_Φ W s D z ζ  := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul g d =>
    first
      | (simp [Pf_LvExp_Φ, TensorProduct.smul_tmul', mul_smul]; done)
      | (simp [Pf_LvExp_Φ, TensorProduct.smul_tmul', TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, mul_smul]; done)
      | (rw [TensorProduct.smul_tmul']; simp [Pf_LvExp_Φ, mul_smul]; done)
      | (rw [TensorProduct.smul_tmul']; simp [Pf_LvExp_Φ, mul_smul]; rfl)
  | add x y hx hy => rw [smul_add, map_add, map_add]; simp only [Pi.add_apply]; rw [hx, hy, smul_add]



