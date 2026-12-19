-- Prove2me | solution 2 for GlobalTheory.WachPlace.exists_positions_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T06:57:10.310511+00:00
-- url     : https://prove2.me/submissions/680bfa63-04d9-4f14-832d-45644f086fcd

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwFonCmpTies
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_97.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantWachModuleBasisOfNonnegJumpsStatement
import Definitions.hex_cd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixCofactorEqQPowFrameStatement
import Definitions.hex_18.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactorStatement
import Definitions.hex_e4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWachModuleMapMatrixReductionCommStatement
import Definitions.hex_1c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachModuleMapMatrixCompMulStatement
import Definitions.hex_32.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximalStatement
import Definitions.hex_be.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContinuousCrystallineMatrixRepOfIntertwinesDetStatement
import Definitions.hex_ff.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatGoodOfBlockExtensionTwistStatement
import Definitions.hex_88.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedLocalSituationOfEmbeddingStatement
import Definitions.hex_a5.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSlotsGlobal
import Theorems.hex_7d.hex_86.Thm_GlobalTheory_WachPlace_exists_positions
import Theorems.hex_c0.hex_00.Thm_GlobalTheory_WachPlace_glue_orbits
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_68.hex_5b.Thm_GlobalTheory_HWL_exists_hw_fon_cmp_ties
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_8a.hex_7e.Thm_GlobalTheory_MemLoc_record_nonempty
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_3e.hex_d0.Thm_GlobalTheory_T_exists_unramifiedLocalSituation_of_embedding
import Theorems.hex_50.hex_bb.Thm_GlobalTheory_WachPlace_GalMats_Chain_res
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_WachPlace_latN_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachPlace
set_option maxHeartbeats 1000000
namespace GlobalTheory.WachPlace
theorem _root_.solution (hBS : GlobalTheory.Published.BhattScholzeCrystallineLattices) {E Ω : Type} [Field E] [NumberField E]
    [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (hd : ¬ (l : ℤ) ∣ NumberField.discr E)
    {σ : Equiv.Perm (E →+* PadicAlgCl l)} (hσ : GlobalTheory.ExpFrame.IsFrobPerm σ) {n t h R : ℕ}
    {J : (E →+* PadicAlgCl l) → Fin n → ℤ} {wt : Fin t → (E →+* PadicAlgCl l) → ℤ}
    (hJ : ∀ i a, 0 ≤ J i a ∧ J i a ≤ h) (hwt : ∀ s i, 0 ≤ wt s i ∧ wt s i ≤ h) {LL : FinExt l}
    (hz : ∃ ζ : ↥LL.1, IsPrimitiveRoot ζ l) (hE : ∀ (τ : E →+* PadicAlgCl l) (x : E), τ x ∈ LL.1)
    {r : (Ω ≃ₐ[E] Ω) →* GL (Fin n) ↥(OL LL)} {ψ : Fin t → (Ω ≃ₐ[E] Ω) →* GL (Fin 1) ↥(OL LL)}
    (hr : GlobalTheory.ExpFrame.CrysWith ((Matrix.GeneralLinearGroup.map (toOm LL)).comp r) fun τ => Finset.univ.val.map (J τ))
    (hψ : ∀ s, GlobalTheory.ExpFrame.CrysWith ((Matrix.GeneralLinearGroup.map (toOm LL)).comp (ψ s)) fun τ => {wt s τ})
    {x : GalMats (Ω ≃ₐ[E] Ω) ↥(OL LL) n t R} {rs : Fin t → Fin R} {dim : Fin (R + 1) → ℕ}
    (hx : x.Chain (residue ↥(OL LL)) r ψ rs dim) {u : ℤ_[l]ˣ} {c : ℤ_[l]} {un : (↥(OL LL))⟦X⟧} {ζ : ↥(OL LL)}
    {jj : ℕ → (↥(OL LL))⟦X⟧ →+* (↥LL.1)⟦X⟧} (hu : (u : ℤ_[l]) = 1 + (l : ℤ_[l]) * c)
    (hun : IsUn l ↥(OL LL) (u : ℤ_[l]) un) (hζ : IsPrimitiveRoot ζ l)
    (hjj : ∀ a ∈ Finset.Ioo 0 l, IsExpAt (OL LL).val.toRingHom (ζ ^ a) (jj a)) :
    ∃ (N : Lat (E →+* PadicAlgCl l) n ↥(OL LL)) (Nψ : Fin t → Lat (E →+* PadicAlgCl l) 1 ↥(OL LL))
      (y : (E →+* PadicAlgCl l) → Slot (ResidueField ↥(OL LL)) n t R),
      LatN l N h u J (OL LL).val.toRingHom jj ∧
      (∀ s, LatN l (Nψ s) h u (fun i _ => wt s i) (OL LL).val.toRingHom jj) ∧
      ∀ i, (y i).Chain (y (σ i)) l (PowerSeries.map (residue ↥(OL LL)) un)
        ((N.P i).map (PowerSeries.map (residue ↥(OL LL)))) ((N.D i).map (PowerSeries.map (residue ↥(OL LL))))
        (fun s => ((Nψ s).P i).map (PowerSeries.map (residue ↥(OL LL))))
        (fun s => ((Nψ s).D i).map (PowerSeries.map (residue ↥(OL LL)))) rs dim := by
  obtain ⟨D⟩ := GlobalTheory.MemLoc.record_nonempty
  obtain ⟨HW, F, ⟨Cm⟩, -⟩ := GlobalTheory.HWL.exists_hw_fon_cmp_ties hBS D.loc D.locA D.locT
  obtain ⟨xg, hxg⟩ := glue_orbits
    (X := (Mx (↥(OL LL))⟦X⟧ n n × Mx (↥(OL LL))⟦X⟧ n n × Mx ↥(OL LL) n n) ×
      (Fin t → Mx (↥(OL LL))⟦X⟧ 1 1 × Mx (↥(OL LL))⟦X⟧ 1 1 × Mx ↥(OL LL) 1 1) ×
      Slot (ResidueField ↥(OL LL)) n t R) σ
    (fun τ d d' =>
      LatAt l d.1.1 d.1.2.1 d.1.2.2 h u (J τ) (OL LL).val.toRingHom jj ∧
      (∀ s, LatAt l (d.2.1 s).1 (d.2.1 s).2.1 (d.2.1 s).2.2 h u (fun _ => wt s τ) (OL LL).val.toRingHom jj) ∧
      d.2.2.Chain d'.2.2 l (PowerSeries.map (residue ↥(OL LL)) un)
        (d.1.1.map (PowerSeries.map (residue ↥(OL LL)))) (d.1.2.1.map (PowerSeries.map (residue ↥(OL LL))))
        (fun s => (d.2.1 s).1.map (PowerSeries.map (residue ↥(OL LL))))
        (fun s => (d.2.1 s).2.1.map (PowerSeries.map (residue ↥(OL LL)))) rs dim)
    (fun i₀ => by
      obtain ⟨K, hA, ι, κ, hκ, hκσ, hi₀, hMG⟩ :=
        GlobalTheory.T.exists_unramifiedLocalSituation_of_embedding (D.loc l) (D.locA l) (D.locT l) (HW l) E Ω hl hd σ hσ LL hz hE i₀
      obtain ⟨N, Nψ, y, hy⟩ := exists_positions F Cm hA (U := fun i => J (κ i)) (wt := fun s i => wt s (κ i))
        (hMG n r _ hr) (fun i a => hJ (κ i) a) (fun s => hMG 1 (ψ s) _ (hψ s)) (fun s i => hwt s (κ i))
        (hx.res ι) hu hun hζ hjj
      exact ⟨ZMod (Module.finrank ℚ_[l] ↥(K0 K)), Equiv.subRight 1, κ,
        fun j => ((N.P j, N.D j, N.Th j), fun s => ((Nψ s).P j, (Nψ s).D j, (Nψ s).Th j), y j),
        hκ, fun j => hκσ j, hi₀, fun j => hy j⟩)
  exact ⟨⟨fun i => (xg i).1.1, fun i => (xg i).1.2.1, fun i => (xg i).1.2.2⟩,
    fun s => ⟨fun i => ((xg i).2.1 s).1, fun i => ((xg i).2.1 s).2.1, fun i => ((xg i).2.1 s).2.2⟩,
    fun i => (xg i).2.2, (latN_iff l _ h u J _ jj).2 fun i => (hxg i).1,
    fun s => (latN_iff l _ h u _ _ jj).2 fun i => (hxg i).2.1 s, fun i => (hxg i).2.2⟩
end GlobalTheory.WachPlace
