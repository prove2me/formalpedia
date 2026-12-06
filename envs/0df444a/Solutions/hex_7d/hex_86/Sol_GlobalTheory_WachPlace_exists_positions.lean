-- Prove2me | solution 1 for GlobalTheory.WachPlace.exists_positions
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:01:28.974414+00:00
-- url     : https://prove2.me/submissions/f4400a1c-f1dd-431f-b899-543048a18b43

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
import Theorems.hex_72.hex_f9.Thm_GlobalTheory_T_frobeniusMatrix_frame_at_primitiveRoot_factor
import Theorems.hex_be.hex_a3.Thm_GlobalTheory_T_isContinuousCrystallineMatrixRep_of_intertwines_det_ne_zero
import Theorems.hex_2c.hex_4e.Thm_GlobalTheory_T_matGood_of_block_extension_twist
import Theorems.hex_67.hex_a2.Thm_GlobalTheory_T_wachRingFacts_unramified_levelOne
import Theorems.hex_04.hex_e4.Thm_GlobalTheory_WachFrame_exists_frame
import Theorems.hex_17.hex_21.Thm_GlobalTheory_WachPlace_FrameHeight_frame_height
import Theorems.hex_0f.hex_a9.Thm_GlobalTheory_WachPlace_eq_zero_of_lrank
import Theorems.hex_db.hex_6c.Thm_GlobalTheory_WachPlace_exists_mapMat
import Theorems.hex_14.hex_19.Thm_GlobalTheory_WachPlace_mapMat_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_invariant_wachModule_basis_of_nonneg_jumps : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Multiset ℤ) (n : ℕ), GlobalTheory.AdmLoc.CrysWith ((D.loc l).PD K) ((HW l).W K 1 LL hA.2.2).emb T.ρ U → (∀ i, ∀ u ∈ U i, 0 ≤ u) → Module.finrank ↥(OL LL) ↥T.L.T = n → ∀ γ : ((HW l).W K 1 LL hA.2.2).Gam, ∃ (b : Module.Basis (Fin n) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) ↥(((HW l).W K 1 LL hA.2.2).N T)) (N : Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) n ↥(OL LL)), IsFrame ((HW l).W K 1 LL hA.2.2) T γ b N := by
  first | exact @GlobalTheory.WachFrame.exists_frame | exact GlobalTheory.WachFrame.exists_frame | (intros; apply GlobalTheory.WachFrame.exists_frame <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
namespace GlobalTheory.WachPlace
section Functor
variable {D : D7} {HW : HWOf D.loc} (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) {l : ℕ} [Fact l.Prime]
  {K LL : FinExt l} (hA : CaseA K LL)
include F Cm
theorem exists_frame {n : ℕ} {r : ↥(GK K) →* GL (Fin n) ↥(OL LL)} {U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Multiset ℤ}
    (hr : MatGood (D.loc l) ((HW l).W K 1 LL hA.2.2).emb r U) (hU : ∀ i, ∀ u ∈ U i, 0 ≤ u) (γ : ((HW l).W K 1 LL hA.2.2).Gam) :
    ∃ (b : Module.Basis (Fin n) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) ↥(((HW l).W K 1 LL hA.2.2).N (latOf r hr.1))) (N : Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) n ↥(OL LL)),
      IsFrame ((HW l).W K 1 LL hA.2.2) (latOf r hr.1) γ b N := by
  have hn : Module.finrank ↥(OL LL) ↥(latOf r hr.1).L.T = n := by
    rw [Module.finrank_eq_card_basis (basisOf r hr.1), Fintype.card_fin]
  exact GlobalTheory.T.exists_invariant_wachModule_basis_of_nonneg_jumps D HW F Cm l K LL hA (latOf r hr.1) U n hr.2 hU hn γ
end Functor
end GlobalTheory.WachPlace
end
end
section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.frobeniusMatrix_cofactor_eq_q_pow_frame : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Multiset ℤ) (n h : ℕ) (γ : ((HW l).W K 1 LL hA.2.2).Gam) (b : Module.Basis (Fin n) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) ↥(((HW l).W K 1 LL hA.2.2).N T)) (N : Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) n ↥(OL LL)), GlobalTheory.AdmLoc.CrysWith ((D.loc l).PD K) ((HW l).W K 1 LL hA.2.2).emb T.ρ U → (∀ i, ∀ u ∈ U i, 0 ≤ u ∧ u ≤ (h : ℤ)) → IsFrame ((HW l).W K 1 LL hA.2.2) T γ b N → ∀ i, ∃ Q : Mx (PowerSeries ↥(OL LL)) n n, (N.P i).map (inc l ↥(OL LL)) * Q = (q l ↥(OL LL) ^ h) • (1 : Mx (PowerSeries ↥(OL LL)) n n) := by
  first | exact @GlobalTheory.WachPlace.FrameHeight.frame_height | exact GlobalTheory.WachPlace.FrameHeight.frame_height | (intros; apply GlobalTheory.WachPlace.FrameHeight.frame_height <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
namespace GlobalTheory.WachPlace
section Functor
variable {D : D7} {HW : HWOf D.loc} (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) {l : ℕ} [Fact l.Prime]
  {K LL : FinExt l} (hA : CaseA K LL)
include F Cm
theorem latAt_of_frame {n h : ℕ} {r : ↥(GK K) →* GL (Fin n) ↥(OL LL)} {U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Fin n → ℤ}
    (hr : MatGood (D.loc l) ((HW l).W K 1 LL hA.2.2).emb r fun i => Finset.univ.val.map (U i)) (hU : ∀ i a, 0 ≤ U i a ∧ U i a ≤ h)
    {γ : ((HW l).W K 1 LL hA.2.2).Gam} {b : Module.Basis (Fin n) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) ↥(((HW l).W K 1 LL hA.2.2).N (latOf r hr.1))} {N : Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) n ↥(OL LL)}
    (hb : IsFrame ((HW l).W K 1 LL hA.2.2) (latOf r hr.1) γ b N) {u : ℤ_[l]ˣ} {c : ℤ_[l]} {ζ : ↥(OL LL)} {jj : ℕ → (↥(OL LL))⟦X⟧ →+* (↥LL.1)⟦X⟧}
    (hγ : (((HW l).W K 1 LL hA.2.2).χΓ γ : ↥(OL LL)) = algebraMap ℤ_[l] ↥(OL LL) (u : ℤ_[l])) (hu : (u : ℤ_[l]) = 1 + (l : ℤ_[l]) * c)
    (hζ : IsPrimitiveRoot ζ l) (hjj : ∀ a ∈ Finset.Ioo 0 l, IsExpAt (OL LL).val.toRingHom (ζ ^ a) (jj a)) (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) :
    LatAt l (N.P i) (N.D i) (N.Th i) h u (U i) (OL LL).val.toRingHom jj := by
  refine ⟨?_, hb.2.2.2 i, ?_⟩
  · refine GlobalTheory.T.frobeniusMatrix_cofactor_eq_q_pow_frame D HW F Cm l K LL hA (latOf r hr.1) (fun i => Finset.univ.val.map (U i)) n h γ b N hr.2
      (fun i v hv => ?_) hb i
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hv
    exact hU i a
  · intro a ha
    obtain ⟨ha0, hal⟩ := Finset.mem_Ioo.mp ha
    have hprim : IsPrimitiveRoot (ζ ^ a) l :=
      hζ.pow_of_coprime a (Nat.coprime_comm.mp
        ((Fact.out : l.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha0 hal)))
    exact GlobalTheory.T.frobeniusMatrix_frame_at_primitiveRoot_factor D HW F Cm l K LL hA (latOf r hr.1) n U γ b N (u : ℤ_[l]) c (ζ ^ a) (jj a) hr.2
      (fun i a => (hU i a).1) hb hγ hu hprim (hjj a ha) i
end Functor
end GlobalTheory.WachPlace
end
end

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
variable {D : D7} {HW : HWOf D.loc} (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) {l : ℕ} [Fact l.Prime]
  {K LL : FinExt l} (hA : CaseA K LL)
include F Cm
set_option maxHeartbeats 1000000
theorem solution {n t h R : ℕ} {r : ↥(GK K) →* GL (Fin n) ↥(OL LL)} {ψ : Fin t → ↥(GK K) →* GL (Fin 1) ↥(OL LL)}
    {U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Fin n → ℤ} {wt : Fin t → ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ℤ}
    (hr : MatGood (D.loc l) ((HW l).W K 1 LL hA.2.2).emb r fun i => Finset.univ.val.map (U i)) (hU : ∀ i a, 0 ≤ U i a ∧ U i a ≤ h)
    (hψ : ∀ s, MatGood (D.loc l) ((HW l).W K 1 LL hA.2.2).emb (ψ s) fun i => {wt s i}) (hwt : ∀ s i, 0 ≤ wt s i ∧ wt s i ≤ h)
    {x : GalMats ↥(GK K) ↥(OL LL) n t R} {rs : Fin t → Fin R} {dim : Fin (R + 1) → ℕ}
    (hx : x.Chain (residue ↥(OL LL)) r ψ rs dim) {u : ℤ_[l]ˣ} {c : ℤ_[l]} {un : (↥(OL LL))⟦X⟧} {ζ : ↥(OL LL)}
    {jj : ℕ → (↥(OL LL))⟦X⟧ →+* (↥LL.1)⟦X⟧} (hu : (u : ℤ_[l]) = 1 + (l : ℤ_[l]) * c) (hun : IsUn l ↥(OL LL) (u : ℤ_[l]) un)
    (hζ : IsPrimitiveRoot ζ l) (hjj : ∀ a ∈ Finset.Ioo 0 l, IsExpAt (OL LL).val.toRingHom (ζ ^ a) (jj a)) :
    ∃ (N : Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) n ↥(OL LL)) (Nψ : Fin t → Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) 1 ↥(OL LL)) (y : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Slot (ResidueField ↥(OL LL)) n t R), ∀ i,
      LatAt l (N.P i) (N.D i) (N.Th i) h u (U i) (OL LL).val.toRingHom jj ∧
      (∀ s, LatAt l ((Nψ s).P i) ((Nψ s).D i) ((Nψ s).Th i) h u (fun _ => wt s i) (OL LL).val.toRingHom jj) ∧
      (y i).Chain (y (i - 1)) l (PowerSeries.map (residue ↥(OL LL)) un) ((N.P i).map (PowerSeries.map (residue ↥(OL LL)))) ((N.D i).map (PowerSeries.map (residue ↥(OL LL)))) (fun s => ((Nψ s).P i).map (PowerSeries.map (residue ↥(OL LL))))
        (fun s => ((Nψ s).D i).map (PowerSeries.map (residue ↥(OL LL)))) rs dim := by
  obtain ⟨γ, hγ⟩ := (GlobalTheory.T.wachRingFacts_unramified_levelOne (HW l) K LL hA).2.2.2.1 u
  have hU0 : ∀ i, ∀ v ∈ Finset.univ.val.map (U i), 0 ≤ v := fun i v hv => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hv
    exact (hU i a).1
  have hone : ∀ w : ℤ, (Finset.univ.val.map fun _ : Fin 1 => w) = {w} := fun w => by simp
  have hψ' : ∀ s, MatGood (D.loc l) ((HW l).W K 1 LL hA.2.2).emb (ψ s)
      (fun i => Finset.univ.val.map fun _ : Fin 1 => wt s i) := fun s => by
    simpa only [hone] using hψ s
  have hψ0 : ∀ s i, ∀ v ∈ Finset.univ.val.map (fun _ : Fin 1 => wt s i), 0 ≤ v := fun s i v hv => by
    rw [hone, Multiset.mem_singleton] at hv
    rw [hv]
    exact (hwt s i).1
  have hrk : ∀ k, MatGood (D.loc l) ((HW l).W K 1 LL hA.2.2).emb (x.rk k) (fun i => Finset.univ.val.map (U i)) :=
    fun k => GlobalTheory.T.isContinuousCrystallineMatrixRep_of_intertwines_det_ne_zero (D.loc l) K LL _ n _ r (x.rk k) _ (x.a k) hr (hx.1 k).1 (hx.1 k).2.1
  have hr2 : ∀ s, MatGood (D.loc l) ((HW l).W K 1 LL hA.2.2).emb (x.r2 s)
      (fun i => Finset.univ.val.map (U i) + {wt s i}) :=
    fun s => GlobalTheory.T.matGood_of_block_extension_twist (D.loc l) (D.locA l) (D.locT l) K LL _ n _ r (ψ s) (x.r2 s) _ _ (x.B s) (x.C s) hr (hψ s)
      (hx.2.2 s).1 (hx.2.2 s).2.2.1 (hx.2.2 s).2.2.2.2.2.2.2.2.2.2
  have hr20 : ∀ s i, ∀ v ∈ Finset.univ.val.map (U i) + {wt s i}, 0 ≤ v := fun s i v hv => by
    rcases Multiset.mem_add.mp hv with hv | hv
    · exact hU0 i v hv
    · rw [Multiset.mem_singleton] at hv
      rw [hv]
      exact (hwt s i).1
  obtain ⟨b0, N0, hb0⟩ := exists_frame F Cm hA hr hU0 γ
  choose bk Nk hbk using fun k : Fin (R + 1) => exists_frame F Cm hA (hrk k) hU0 γ
  choose bψ Nψ hbψ using fun s : Fin t => exists_frame F Cm hA (hψ' s) (hψ0 s) γ
  choose b2 N2 hb2 using fun s : Fin t => exists_frame F Cm hA (hr2 s) (hr20 s) γ
  choose Aa hAa1 hAa2 hAa3 using fun k : Fin (R + 1) =>
    exists_mapMat F hA (hrk k) hr (hbk k) hb0 hγ hun (hx.1 k).1
  choose Ab hAb1 hAb2 hAb3 using fun k : Fin R =>
    exists_mapMat F hA (hrk k.castSucc) (hrk k.succ) (hbk k.castSucc) (hbk k.succ) hγ hun (hx.2.1 k).1
  choose AB hAB1 hAB2 hAB3 using fun s : Fin t =>
    exists_mapMat F hA (hr2 s) hr (hb2 s) hb0 hγ hun (hx.2.2 s).1
  choose AB' hAB'1 hAB'2 hAB'3 using fun s : Fin t =>
    exists_mapMat F hA (hr2 s) (hrk (rs s).succ) (hb2 s) (hbk (rs s).succ) hγ hun (hx.2.2 s).2.1
  choose AC hAC1 hAC2 hAC3 using fun s : Fin t =>
    exists_mapMat F hA (hr2 s) (hψ' s) (hb2 s) (hbψ s) hγ hun (hx.2.2 s).2.2.1
  choose AE hAE1 hAE2 hAE3 using fun s : Fin t =>
    exists_mapMat F hA (hrk (rs s).castSucc) (hr2 s) (hbk (rs s).castSucc) (hb2 s) hγ hun (hx.2.2 s).2.2.2.1
  choose AZ hAZ1 hAZ2 hAZ3 using fun s : Fin t =>
    exists_mapMat F hA (hrk (rs s).castSucc) (hψ' s) (hbk (rs s).castSucc) (hbψ s) hγ hun (a := 0)
      (fun g => by simp)
  refine ⟨N0, Nψ, fun i =>
    { Pk := fun k => ((Nk k).P i).map (PowerSeries.map (residue ↥(OL LL)))
      Dk := fun k => ((Nk k).D i).map (PowerSeries.map (residue ↥(OL LL)))
      A := fun k => (Aa k i).map (PowerSeries.map (residue ↥(OL LL)))
      Bb := fun k => (Ab k i).map (PowerSeries.map (residue ↥(OL LL)))
      P2 := fun s => ((N2 s).P i).map (PowerSeries.map (residue ↥(OL LL)))
      D2 := fun s => ((N2 s).D i).map (PowerSeries.map (residue ↥(OL LL)))
      B := fun s => (AB s i).map (PowerSeries.map (residue ↥(OL LL)))
      B' := fun s => (AB' s i).map (PowerSeries.map (residue ↥(OL LL)))
      C := fun s => (AC s i).map (PowerSeries.map (residue ↥(OL LL)))
      E := fun s => (AE s i).map (PowerSeries.map (residue ↥(OL LL))) }, fun i => ⟨?_, fun s => ?_, ?_⟩⟩
  · exact latAt_of_frame F Cm hA hr hU hb0 hγ hu hζ hjj i
  · exact latAt_of_frame F Cm hA (hψ' s) (fun i _ => hwt s i) (hbψ s) hγ hu hζ hjj i
  · refine ⟨fun k => ⟨hAa2 k i, (hAa3 k i).trans (hx.1 k).2.2⟩, fun k => ?_,
      fun s => ⟨hAB2 s i, hAC2 s i, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact mapMat_mul hA (hAb1 k) (hAa1 k.succ) (hAa1 k.castSucc) (hx.2.1 k).2 i
    · exact (mapMat_mul hA (hAE1 s) (hAB1 s) (hAa1 (rs s).castSucc) (hx.2.2 s).2.2.2.2.1.symm i).symm
    · have h0 := mapMat_mul hA (hAE1 s) (hAC1 s) (hAZ1 s) (hx.2.2 s).2.2.2.2.2.1.symm i
      have hz := eq_zero_of_lrank _ ((hAZ3 s i).trans (by simp))
      exact h0.symm.trans hz
    · exact mapMat_mul hA (hAB'1 s) (hAa1 (rs s).succ) (hAB1 s) (hx.2.2 s).2.2.2.2.2.2.1 i
    · exact (hAE3 s i).trans (hx.2.2 s).2.2.2.2.2.2.2.1
    · exact (hAC3 s i).trans (hx.2.2 s).2.2.2.2.2.2.2.2.1
    · exact (hAB'3 s i).trans (hx.2.2 s).2.2.2.2.2.2.2.2.2.1
