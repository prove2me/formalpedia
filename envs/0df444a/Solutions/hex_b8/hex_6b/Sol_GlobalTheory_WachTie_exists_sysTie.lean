-- Prove2me | solution 1 for GlobalTheory.WachTie.exists_sysTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:53:02.68909+00:00
-- url     : https://prove2.me/submissions/f1d181fc-7f67-4d01-8726-b2731d2f047d

import Mathlib
import Definitions.hex_6b.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MapCSmulMulVec
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordApply
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedRootSubOnePow
import Definitions.hex_db.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfAlgHomEqMul
import Definitions.hex_27.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueAlgHomOfPadicLocalization
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletedLocalisationInvariants
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_48.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootCoeffRingOfGood
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapPadicIntFinExtInjective
import Definitions.hex_e2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardTorsionMulFinrank
import Definitions.hex_f3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemXSmulOfProjective
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAddPiSmul
import Definitions.hex_85.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordInjectiveRangeMem
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixGamma
import Definitions.hex_6a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixFrobenius
import Definitions.hex_2e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearMatrixComm
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulVecSmul
import Definitions.hex_6d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantCoboundaries
import Theorems.hex_b6.hex_fc.Thm_GlobalTheory_WachTie_MatF_exists_matrix_frobenius
import Theorems.hex_ba.hex_96.Thm_GlobalTheory_WachTie_coord_injective_range_mem
import Theorems.hex_3e.hex_8e.Thm_GlobalTheory_WachTie_exists_invariant_basis
import Theorems.hex_fd.hex_f6.Thm_GlobalTheory_WachTie_exists_matrix_gamma
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_WachTie_matrices_comm
import Theorems.hex_02.hex_95.Thm_P2M_GlobalTheory_WachTie_coord_comm_____16f95e798118


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.NB GlobalTheory.CycFr
open GlobalTheory GlobalTheory.WachTie
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) {l : ℕ}
namespace GlobalTheory.WachTie
theorem _root_.solution (R : Fr l O) (j : O⟦X⟧ →ₐ[O] O⟦X⟧) (jE : (ZMod n → R.EE) →ₐ[O] W.EE)
    (h : FrTie W R j) (hE : EETie W R j jE) (hs : W.s = 1) (hp : PD.p ≠ 2)
    (hc : IsUnit (W.DelF.card : O)) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) {r : ℕ}
    (hb : Nonempty (Module.Basis (Fin r) (LetA O n) ↥(W.N T))) :
    ∃ (b : Module.Basis (Fin r) (LetA O n) ↥(W.N T)) (S : Sys R n r), SysTie W R jE T b S := by
  obtain ⟨b, hb⟩ := GlobalTheory.WachTie.exists_invariant_basis W T hc hb
  obtain ⟨t1, t2, t3⟩ := GlobalTheory.WachTie.coord_injective_range_mem W R j jE T b h hE hb hT
  obtain ⟨Gm, g1, g2⟩ := GlobalTheory.WachTie.exists_matrix_gamma W R j jE T b h hE hb
  obtain ⟨M, Φ, f1, f2⟩ := GlobalTheory.WachTie.MatF.exists_matrix_frobenius W R j jE T b h hE hb hs hc
  let S : Sys R n r := ⟨M, Φ, Gm, g1, f1, GlobalTheory.WachTie.matrices_comm W R j jE T b h hE hb M Φ Gm g2 f2⟩
  obtain ⟨s1, s2⟩ := GlobalTheory.WachTie.coord_comm_φ_γ W R j jE T b h hE hb S g2 f2
  have hK := W.gamK_eq_one hs hp
  refine ⟨b, S, hb, t1, t2, t3, s1, s2, ?_, ?_⟩
  · set Θ := coord W R jE T (fun k => (b k : W.DD T))
    have hm : ∀ y, (∃ x, Θ x = y) ↔ ∀ δ ∈ W.DelF, W.γD T δ y = y := fun y =>
      show y ∈ LinearMap.range Θ ↔ y ∈ DDinv W T by rw [t2]
    have hz : ∀ x y, (x, y) ∈ S.Z1 ↔ (Θ x, Θ y) ∈ herrCocycles (W.γD T W.gam) (W.φD T) := by
      intro x y
      simp only [Sys.Z1, herrCocycles, LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.id_apply]
      rw [← s1, ← s2, ← map_sub, ← map_sub, ← map_neg, ← map_add, map_eq_zero_iff _ t1]
    ext ⟨y, z⟩
    simp only [LocWach.wachCocyclesDelta, herrZ1Δ, hK, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.prodMap_apply, LinearMap.id_apply, sub_eq_zero, Prod.mk.injEq,
      Submodule.mem_map, Prod.exists]
    constructor
    · rintro ⟨x, x', hx, rfl, rfl⟩
      exact ⟨(hz _ _).1 hx, fun d hd => ⟨(hm _).1 ⟨x, rfl⟩ d hd, (hm _).1 ⟨x', rfl⟩ d hd⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := (hm y).2 fun d hd => (h2 d hd).1
      obtain ⟨x', rfl⟩ := (hm z).2 fun d hd => (h2 d hd).2
      exact ⟨x, x', (hz _ _).2 h1, rfl, rfl⟩
  · rw [wachDeltaInvariantCoboundaries, ← t2, hK, Sys.B1, ← LinearMap.range_comp, ← LinearMap.range_comp]
    congr 1
    refine LinearMap.ext fun x => ?_
    refine Prod.ext ?_ ?_
    · exact (map_sub _ _ _).trans (congrArg₂ (· - ·) (s1 x) rfl)
    · exact (map_sub _ _ _).trans (congrArg₂ (· - ·) (s2 x) rfl)
end GlobalTheory.WachTie
