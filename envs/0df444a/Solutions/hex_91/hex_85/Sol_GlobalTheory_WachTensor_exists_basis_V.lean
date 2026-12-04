-- Prove2me | solution 1 for GlobalTheory.WachTensor.exists_basis_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:34.776063+00:00
-- url     : https://prove2.me/submissions/3eec185f-d01f-4ac7-9769-9a400aced95f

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
theorem _root_.solution [IsFractionRing O LL] (T : LocLat G Qp LL O) {ι : Type}
    (t : Module.Basis ι O ↥T.L.T) : ∃ b : Module.Basis ι LL T.V, ∀ i, b i = (t i : T.V) := by
  have h1 : LinearIndependent O fun i => (t i : T.V) :=
    t.linearIndependent.map' T.L.T.subtype (Submodule.ker_subtype _)
  have h2 : LinearIndependent LL fun i => (t i : T.V) := (LinearIndependent.iff_fractionRing O LL).1 h1
  refine ⟨Module.Basis.mk h2 ?_, fun i => Module.Basis.mk_apply _ _ i⟩
  rw [← T.L.span, Submodule.span_le]
  intro x hx
  have h3 : (⟨x, hx⟩ : ↥T.L.T) ∈ Submodule.span O (Set.range t) := by rw [t.span_eq]; trivial
  have h4 := Submodule.mem_map_of_mem (f := T.L.T.subtype) h3
  rw [Submodule.map_span, ← Set.range_comp] at h4
  exact Submodule.span_le_restrictScalars O LL _ h4
end GlobalTheory.WachTensor
