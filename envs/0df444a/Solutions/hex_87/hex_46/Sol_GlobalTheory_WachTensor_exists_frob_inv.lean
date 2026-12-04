-- Prove2me | solution 1 for GlobalTheory.WachTensor.exists_frob_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:07.827466+00:00
-- url     : https://prove2.me/submissions/d661e46e-8eef-4eda-a809-462d3ced0d92

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnitDualParts
import Definitions.hex_02.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GammaStableInverse
import Definitions.hex_c0.hex_41.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachLettersFree
import Definitions.hex_e9.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineSubrepresentation
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_35.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoEquivariant
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisDD
import Theorems.hex_4e.hex_95.Thm_GlobalTheory_WachTensor_map_smul_alg
import Theorems.hex_55.hex_26.Thm_GlobalTheory_WachTensor_exists_basis_jD
import Theorems.hex_3f.hex_b1.Thm_GlobalTheory_EtaleExact_eq_top_DD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachTensor
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts GlobalTheory.EtaleExact
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA)
namespace GlobalTheory.WachTensor
theorem _root_.solution (hm : ∀ m : Ideal W.EE, m.IsMaximal → m.map E.ioE.toRingHom ≠ ⊤)
    (hφ : Function.Surjective φR) (T : LocLat G Qp LL O) {ι : Type} [Fintype ι]
    (e : Module.Basis ι W.EE (W.DD T)) :
    Submodule.span W.EE (Set.range fun i => W.φD T (e i)) = ⊤ := by
  refine eq_top_DD E hm T _ ?_
  obtain ⟨c, hc⟩ := exists_basis_jD E T e
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ : ∃ x, TWmap φR T x = y :=
    TensorProduct.map_surjective (g := φR.toLinearMap) hφ Function.surjective_id y
  rw [← c.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [TWmap, map_smul_alg]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨W.φD T (e i),
    Submodule.subset_span ⟨i, rfl⟩, ?_⟩)
  rw [E.jD_φ, hc]
  rfl
end GlobalTheory.WachTensor
