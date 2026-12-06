-- Prove2me | solution 1 for GlobalTheory.T.sum_localCongruenceLength_eq_rationalLength
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:13:26.367972+00:00
-- url     : https://prove2.me/submissions/a7583bc4-cfae-4da4-a11c-79a8197341c8

import Mathlib
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLocalCongruenceLengthEqRationalLength
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_8f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLocalCongruenceLengthEqRationalLengthStatement
import Theorems.hex_d6.hex_1f.Thm_Formalism_L2_NCov_disjoint_part_off
import Theorems.hex_a6.hex_40.Thm_Formalism_L2_finite_chooseBasisIndex
import Theorems.hex_b3.hex_56.Thm_Formalism_L2_finrank_V
import Theorems.hex_ce.hex_88.Thm_Formalism_L2_gens_hypsTw
import Theorems.hex_31.hex_ff.Thm_Formalism_L2_psiO_apply
import Theorems.hex_4a.hex_dd.Thm_GlobalTheory_EtaJoinSum_castInv_mem
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_EtaJoinSum_etaLoc_eq_loc
import Theorems.hex_b9.hex_84.Thm_GlobalTheory_EtaJoinSum_length_loc
import Theorems.hex_aa.hex_93.Thm_GlobalTheory_EtaJoinSum_mem_gK
import Theorems.hex_2c.hex_a6.Thm_GlobalTheory_EtaJoinSum_zrat_loc
import Theorems.hex_51.hex_3d.Thm_GlobalTheory_NLocPlace_vAdd_int
import Theorems.hex_3c.hex_54.Thm_GlobalTheory_T_congruenceLength_finset_sup_eq_sum
import Theorems.hex_e6.hex_4b.Thm_GlobalTheory_T_finiteLength_lattice_projection_quotient
import Theorems.hex_9f.hex_0b.Thm_GlobalTheory_T_goodEigSum_sup_compl_eigSum_eq_top
import Theorems.hex_14.hex_c3.Thm_GlobalTheory_T_heckeEigenspaceSum_disjoint_compl
import Theorems.hex_94.hex_37.Thm_GlobalTheory_T_integralFormLattice_eq_sum_localised_lattices
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_T_latticeProjection_baseChange_dvr_comm
import Theorems.hex_9d.hex_12.Thm_GlobalTheory_T_lattice_inf_subspace_baseChange_dvr
import Theorems.hex_cf.hex_e4.Thm_GlobalTheory_T_normalizedLength_latticeQuotient_baseChange_eq
import Theorems.hex_99.hex_93.Thm_GlobalTheory_T_rationalForm_eq_sum_localisation_projections
import Theorems.hex_a0.hex_a6.Thm_GlobalTheory_T_span_image_semilinear_lattice_eq
import Theorems.hex_35.hex_ed.Thm_P2M_GlobalTheory_T_disjoint_finset_sup_of_supIndep_sup__6d5eb6bbcc7e
import Theorems.hex_a0.hex_26.Thm_P2M_GlobalTheory_T_fg_inf_sup_of_isCompl__cc7428ca342a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
namespace GlobalTheory.NLocPlace
theorem ec_int_resChar_unit : ∀ (D : D7) (M : MtFam D) (B : NLocBase D M) (j : ℕ) (w : D.what₂.places.Pl),
    (∀ a : 𝓞 D.what₂.LL, B.ec j w (a : D.what₂.LL) ∈ (algebraMap (B.Oc j w) (FractionRing (B.Oc j w))).range) ∧
    ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) ∈ (D.plEq w).asIdeal ∧
    ∀ (a : 𝓞 D.what₂.LL) (z : B.Oc j w), algebraMap (B.Oc j w) (FractionRing (B.Oc j w)) z = B.ec j w (a : D.what₂.LL) →
      (a ∈ (D.plEq w).asIdeal ↔ ¬ IsUnit z) := by
  intro D M B j w
  have hinj : Function.Injective (algebraMap (B.Oc j w) (FractionRing (B.Oc j w))) :=
    IsFractionRing.injective _ _

  have hval : ∀ x : D.what₂.LL, x ≠ 0 → D.what₂.places.val w x = ((vAdd (D.plEq w) x : ℤ) : WithTop ℤ) :=
    fun x hx => D.val_eq w x hx

  have hsum : ∀ x : D.what₂.LL, x ≠ 0 → vAdd (D.plEq w) x + vAdd (D.plEq w) x⁻¹ = 0 := by
    intro x hx
    have h1 : D.what₂.places.val w (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx, AddValuation.map_one]
    rw [AddValuation.map_mul, hval x hx, hval x⁻¹ (inv_ne_zero hx), ← WithTop.coe_add] at h1
    exact_mod_cast h1
  refine ⟨?_, ?_, ?_⟩
  · intro a
    apply (B.ec_w j w _).1
    by_cases ha : (a : D.what₂.LL) = 0
    · rw [ha, AddValuation.map_zero]; exact le_top
    · rw [hval _ ha]
      exact_mod_cast (vAdd_int D w a ha).1
  · have hp0 : (((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) : D.what₂.LL) ≠ 0 := by
      push_cast; exact Nat.cast_ne_zero.2 (D.what₂.places.resChar_prime w).ne_zero
    rw [(vAdd_int D w _ hp0).2]
    have h1 := D.what₂.places.val_resChar w
    have hc : (((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) : D.what₂.LL) = ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) := by
      push_cast; rfl
    rw [← hc, hval _ hp0] at h1
    have h2 : vAdd (D.plEq w) (((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) : D.what₂.LL) = (D.what₂.places.ramIdx w : ℤ) :=
      WithTop.coe_injective h1
    rw [h2]
    exact_mod_cast D.what₂.places.ramIdx_pos w
  · intro a z hz
    by_cases ha : (a : D.what₂.LL) = 0
    · have ha' : a = 0 := by exact_mod_cast ha
      have hz0 : z = 0 := hinj (by rw [hz, ha, map_zero, map_zero])
      subst ha' hz0
      simp
    · have hec : B.ec j w (a : D.what₂.LL) ≠ 0 := by
        rw [map_ne_zero]; exact ha
      obtain ⟨hnn, hiff⟩ := vAdd_int D w a ha
      have hs := hsum _ ha
      rw [hiff]
      constructor
      · rintro hpos ⟨u, hu⟩
        have h1 : algebraMap (B.Oc j w) (FractionRing (B.Oc j w)) (↑u⁻¹ : B.Oc j w) = B.ec j w (a : D.what₂.LL)⁻¹ := by
          rw [map_inv₀, ← hz, ← hu]
          apply eq_inv_of_mul_eq_one_right
          rw [← map_mul, Units.mul_inv, map_one]
        have h2 := (B.ec_w j w (a : D.what₂.LL)⁻¹).2 ⟨_, h1⟩
        rw [hval _ (inv_ne_zero ha)] at h2
        have h3 : (0 : ℤ) ≤ vAdd (D.plEq w) (a : D.what₂.LL)⁻¹ := by exact_mod_cast h2
        omega
      · intro hnu
        by_contra hle
        have h0 : vAdd (D.plEq w) (a : D.what₂.LL)⁻¹ = 0 := by omega
        have h2 : 0 ≤ D.what₂.places.val w (a : D.what₂.LL)⁻¹ := by
          rw [hval _ (inv_ne_zero ha), h0]; rfl
        obtain ⟨y, hy⟩ := (B.ec_w j w _).1 h2
        apply hnu
        have hzy : z * y = 1 := hinj (by rw [map_mul, map_one, hz, hy, ← map_mul, mul_inv_cancel₀ ha, map_one])
        exact ⟨⟨z, y, hzy, by rw [mul_comm]; exact hzy⟩, rfl⟩
end GlobalTheory.NLocPlace
end
section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.coeffEmbedding_integers_resChar_unit : ∀ (D : D7) (M : MtFam D) (B : NLocBase D M) (j : ℕ) (w : D.what₂.places.Pl), (∀ a : 𝓞 D.what₂.LL, B.ec j w (a : D.what₂.LL) ∈ (algebraMap (B.Oc j w) (FractionRing (B.Oc j w))).range) ∧ ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) ∈ (D.plEq w).asIdeal ∧ ∀ (a : 𝓞 D.what₂.LL) (z : B.Oc j w), algebraMap (B.Oc j w) (FractionRing (B.Oc j w)) z = B.ec j w (a : D.what₂.LL) → (a ∈ (D.plEq w).asIdeal ↔ ¬ IsUnit z) := by
  first | exact @GlobalTheory.NLocPlace.ec_int_resChar_unit | exact GlobalTheory.NLocPlace.ec_int_resChar_unit | (intros; apply GlobalTheory.NLocPlace.ec_int_resChar_unit <;> assumption)
end
section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
noncomputable section
namespace GlobalTheory.EtaJoinSum
variable {D : D7} {M : MtFam D}
theorem sum_etaLoc_eq_etaRat : ∀ (D : D7) (M : MtFam D) (T : NormalizedLocalCompatibility D M) (j : ℕ) (w : D.what₂.places.Pl), 1 ≤ j → j ≤ D.R.m → D.what₂.muAt w ≠ D.what₂.mu0 → HeckeStdTw T.B → LatStable T.B j w → ZRat D (D.what₂.muTw w) j → (∀ i ∈ D.nd.locs j w, SpecPr D i) → D.what₂.etaJ j w = etaRat D (D.what₂.muTw w) j w := by
  intro D M T j w h1 h2 hw hstd hlat hZ hSP
  classical
  rw [D.etaJ_tie j w h1 h2]
  set F := (D.nd.locs j w).attach with hF
  set U := ratSub D (D.what₂.muTw w) j (Idx.Z0 D (D.what₂.muTw w) j) with hU
  set U' := ratSub D (D.what₂.muTw w) j (Idx.Z0 D (D.what₂.muTw w) j)ᗮ with hU'
  set G' := Submodule.span (FractionRing (T.B.Oc j w)) (T.B.iV j w '' (U : Set _)) with hG'
  set B' := Submodule.span (FractionRing (T.B.Oc j w)) (T.B.iV j w '' (U' : Set _)) with hB'
  set GK : {i // i ∈ D.nd.locs j w} → Submodule (FractionRing (T.B.Oc j w)) (T.B.V j w) :=
    fun i => gK T i ↑(D.nd.Zgood i.1) with hGK
  set BK : {i // i ∈ D.nd.locs j w} → Submodule (FractionRing (T.B.Oc j w)) (T.B.V j w) :=
    fun i => gK T i (↑(D.nd.Zgood i.1))ᶜ with hBK

  have hfin : ∀ i ∈ F, qLen ((GK i).restrictScalars (T.B.Oc j w)) (lO T i)
      ((BK i).restrictScalars (T.B.Oc j w)) ≠ ⊤ := by
    intro i _
    rw [hGK, hBK]
    simp only []
    rw [length_loc]
    have hZi := zrat_loc i.2 hZ
    have hfg : (D.nd.MtIn i.1).FG := by
      unfold NData.MtIn
      rw [LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map _
    have hspan : Submodule.span (FractionRing (D.nd.O i.1)) (↑(D.nd.MtIn i.1) : Set (TensorProduct (D.nd.O i.1) (FractionRing (D.nd.O i.1)) (D.nd.Mt i.1))) = ⊤ := by
      rw [eq_top_iff]
      rintro z -
      induction z using TensorProduct.induction_on with
      | zero => exact Submodule.zero_mem _
      | tmul k m =>
        have e : k ⊗ₜ[D.nd.O i.1] m = k • ((1 : FractionRing (D.nd.O i.1)) ⊗ₜ[D.nd.O i.1] m) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [e]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      | add x y hx hy => exact Submodule.add_mem _ hx hy
    exact (GlobalTheory.T.finiteLength_lattice_projection_quotient (D.nd.O i.1) (FractionRing (D.nd.O i.1)) _ (D.nd.MtIn i.1) _ _ hfg (GlobalTheory.T.heckeEigenspaceSum_disjoint_compl D i.1 _)).resolve_right
      (not_not.2 ⟨hspan, GlobalTheory.T.goodEigSum_sup_compl_eigSum_eq_top D i.1 hZi (hSP i.1 i.2)⟩)

  obtain ⟨hint, hlw, hunit⟩ := GlobalTheory.T.coeffEmbedding_integers_resChar_unit D M T.B j w
  have hfinI := finite_chooseBasisIndex (D := D) j w
  haveI := Fintype.ofFinite (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j))
  let b := Module.Free.chooseBasis D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j)
  haveI : FiniteDimensional D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j) := Module.Finite.of_basis b
  have hb := T.B.iV_basis j w b
  have hjinj : Function.Injective (D.what₂.jMt (D.what₂.muTw w) j) := by
    have hli := (D.what₂.jMt_basis (D.what₂.muTw w) j b).1
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have hsum := b.sum_repr y
    rw [← hsum, map_sum] at hy
    simp only [LinearMap.map_smulₛₗ] at hy
    have hz := Fintype.linearIndependent_iff.1 hli _ hy
    rw [← hsum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [(map_eq_zero_iff _ D.what₂.embLL.injective).1 (hz a), zero_smul]
  have hc : IsCompl U U' := by
    refine ⟨Submodule.disjoint_def.2 fun x hx hx' => hjinj ?_, codisjoint_iff.2 hZ⟩
    rw [map_zero]
    exact Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _ hx hx'
  have hup : Submodule.span (T.B.Oc j w) (T.B.iV j w '' (up D (D.what₂.muTw w) j : Set _)) =
      G'.restrictScalars (T.B.Oc j w) ⊓ (Submodule.span (T.B.Oc j w) (T.B.iV j w '' (lat D (D.what₂.muTw w) j : Set _)) ⊔ B'.restrictScalars (T.B.Oc j w)) :=
    GlobalTheory.T.latticeProjection_baseChange_dvr_comm D.what₂.LL (T.B.Oc j w) (T.B.ec j w) _ (T.B.V j w) (T.B.iV j w) _ b hb.1 hint
      (lat D (D.what₂.muTw w) j) U U' hc
  have hlow : Submodule.span (T.B.Oc j w) (T.B.iV j w '' (low D (D.what₂.muTw w) j : Set _)) =
      Submodule.span (T.B.Oc j w) (T.B.iV j w '' (lat D (D.what₂.muTw w) j : Set _)) ⊓ G'.restrictScalars (T.B.Oc j w) :=
    GlobalTheory.T.lattice_inf_subspace_baseChange_dvr D.what₂.LL (T.B.Oc j w) (T.B.ec j w) _ (T.B.V j w) (T.B.iV j w) _ b hb.1 hint
      (lat D (D.what₂.muTw w) j) U
  have hlatFG : (lat D (D.what₂.muTw w) j).FG := by
    have hfs : (genSet D (D.what₂.muTw w) j).Finite :=
      Set.Finite.preimage hjinj.injOn (D.what₂.MtLat (D.what₂.muTw w) j).gen.finite_toSet
    exact ⟨hfs.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩
  have hupFG : (up D (D.what₂.muTw w) j).FG :=
    GlobalTheory.T.fg_inf_sup_of_isCompl' D.what₂.LL _ (lat D (D.what₂.muTw w) j) U U' hlatFG hc
  have hlowle : low D (D.what₂.muTw w) j ≤ up D (D.what₂.muTw w) j :=
    le_inf inf_le_right (inf_le_left.trans le_sup_left)
  have hlen := GlobalTheory.T.normalizedLength_latticeQuotient_baseChange_eq D.what₂.LL (T.B.Oc j w) (T.B.ec j w) _ (T.B.V j w) (T.B.iV j w) _ b hb.1 hint
    (D.plEq w) (D.what₂.places.resChar w) (D.what₂.places.resChar_prime w) hlw hunit
    (up D (D.what₂.muTw w) j) (low D (D.what₂.muTw w) j) hupFG hlowle
  have hlatC : Submodule.span (T.B.Oc j w) (T.B.iV j w '' (lat D (D.what₂.muTw w) j : Set _)) = latC T.B j w :=
    GlobalTheory.T.span_image_semilinear_lattice_eq D.what₂.LL (T.B.Oc j w) (T.B.ec j w) _ (T.B.V j w) (T.B.iV j w) hint _
  have hglob : etaRat D (D.what₂.muTw w) j w =
      ((qLen (G'.restrictScalars (T.B.Oc j w)) (latC T.B j w) (B'.restrictScalars (T.B.Oc j w))).toNat : ℚ) /
      ((Module.length (T.B.Oc j w) (T.B.Oc j w ⧸ Ideal.span {((D.what₂.places.resChar w : ℕ) : T.B.Oc j w)})).toNat : ℚ) := by
    rw [show etaRat D (D.what₂.muTw w) j w = Formalism.L2.Col.lenUW (D.plEq w) (up D (D.what₂.muTw w) j) (low D (D.what₂.muTw w) j) from rfl, ← hlen]
    unfold lenUnit qLen
    rw [hup, hlow, hlatC]

  obtain ⟨hfd, -⟩ := finrank_V T.B j w
  haveI := hfd
  obtain ⟨hS, -, -⟩ := gens_hypsTw T.B hstd h1 h2 (Or.inl hw)
  have hinjK := IsFractionRing.injective (T.B.Oc j w) (FractionRing (T.B.Oc j w))
  have hpart : ∀ (i : {i // i ∈ D.nd.locs j w}) (Y : Set (D.nd.X i.1)),
      gK T i Y ≤ NCov.part (heckeAlg T.B j w) (T.mx j w i.1) := by
    intro i Y z hz
    obtain ⟨y, -, rfl⟩ := (mem_gK T i Y z).1 hz
    exact (T.Psi_range j w i.1 i.2 _).2 ⟨y, rfl⟩
  have hindP : F.SupIndep (fun i : {i // i ∈ D.nd.locs j w} =>
      NCov.part (heckeAlg T.B j w) (T.mx j w i.1)) := by
    rw [Finset.supIndep_iff_disjoint_erase]
    intro i _
    refine (NCov.disjoint_part_off hinjK hS (T.mx j w i.1)).mono_right (Finset.sup_le fun i' hi' => ?_)
    have hne : T.mx j w i'.1 ≠ T.mx j w i.1 := fun e =>
      Finset.ne_of_mem_erase hi' (Subtype.ext (T.mx_inj j w i'.2 i.2 e))
    unfold NCov.part NCov.off
    exact iSup₂_le fun ψ hψ => le_iSup₂_of_le (f := fun ψ (_ : NCov.cls ψ ≠ T.mx j w i.1) =>
      NCov.W (heckeAlg T.B j w) (NCov.pt ψ)) ψ (hψ ▸ hne) le_rfl
  have hindGB : F.SupIndep (fun i => GK i ⊔ BK i) := by
    rw [Finset.supIndep_iff_disjoint_erase] at hindP ⊢
    intro i hi
    exact (hindP i hi).mono (sup_le (hpart i _) (hpart i _))
      (Finset.sup_mono_fun fun i' _ => sup_le (hpart i' _) (hpart i' _))
  have hdisGB : ∀ i ∈ F, Disjoint (GK i) (BK i) := by
    intro i _
    rw [Submodule.disjoint_def]
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := (mem_gK T i _ z).1 hz
    obtain ⟨y', hy', e⟩ := (mem_gK T i _ _).1 hz'
    have e' := T.Psi_inj j w i.1 i.2 e
    have h0 : y = 0 := Submodule.disjoint_def.1 (GlobalTheory.T.heckeEigenspaceSum_disjoint_compl D i.1 _) y hy (e' ▸ hy')
    rw [h0, map_zero]
  have hdS := GlobalTheory.T.disjoint_finset_sup_of_supIndep_sup' (FractionRing (T.B.Oc j w)) (T.B.V j w) _ F GK BK hindGB hdisGB
  have hGle : G' ≤ F.sup GK := Submodule.span_le.2 (by
    rintro _ ⟨y, hy, rfl⟩
    rw [GlobalTheory.T.rationalForm_eq_sum_localisation_projections D M T j w h1 h2 hw hstd y]
    refine Submodule.sum_mem _ fun i hi => Finset.le_sup (f := GK) hi ?_
    exact (mem_gK T i _ _).2 ⟨_, (hSP i.1 i.2).1 _ ((castInv_mem i.2 y).1 hy), rfl⟩)
  have hBle : B' ≤ F.sup BK := Submodule.span_le.2 (by
    rintro _ ⟨y, hy, rfl⟩
    rw [GlobalTheory.T.rationalForm_eq_sum_localisation_projections D M T j w h1 h2 hw hstd y]
    refine Submodule.sum_mem _ fun i hi => Finset.le_sup (f := BK) hi ?_
    exact (mem_gK T i _ _).2 ⟨_, (hSP i.1 i.2).2 _ ((castInv_mem i.2 y).2 hy), rfl⟩)
  have htop : G' ⊔ B' = ⊤ := by
    have hUU : U ⊔ U' = ⊤ := hZ
    rw [eq_top_iff, ← hb.2]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    have hm : b a ∈ U ⊔ U' := by rw [hUU]; exact Submodule.mem_top
    obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 hm
    show T.B.iV j w (b a) ∈ G' ⊔ B'
    rw [← e, map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨u, hu, rfl⟩) (Submodule.subset_span ⟨u', hu', rfl⟩)
  have key : ∀ {a c d e : Submodule (FractionRing (T.B.Oc j w)) (T.B.V j w)},
      a ≤ c → d ≤ e → a ⊔ d = ⊤ → Disjoint c e → c = a := by
    intro a c d e hac hde had hce
    refine le_antisymm ?_ hac
    calc c = (a ⊔ d) ⊓ c := by rw [had, top_inf_eq]
      _ = a ⊔ d ⊓ c := sup_inf_assoc_of_le d hac
      _ ≤ a := sup_le le_rfl fun x hx => by
        rw [Submodule.disjoint_def.1 hce x hx.2 (hde hx.1)]
        exact a.zero_mem
  have hEGK : F.sup GK = G' := key hGle hBle htop hdS
  have hEBK : F.sup BK = B' := key hBle hGle (by rw [sup_comm]; exact htop) hdS.symm
  have hrs : ∀ (s : Finset {i // i ∈ D.nd.locs j w})
      (f : {i // i ∈ D.nd.locs j w} → Submodule (FractionRing (T.B.Oc j w)) (T.B.V j w)),
      s.sup (fun i => (f i).restrictScalars (T.B.Oc j w)) = (s.sup f).restrictScalars (T.B.Oc j w) := fun s f =>
    (map_finset_sup (Submodule.restrictScalarsLatticeHom (T.B.Oc j w) (FractionRing (T.B.Oc j w)) (T.B.V j w)) s f).symm
  have hEG : F.sup (fun i => (GK i).restrictScalars (T.B.Oc j w)) = G'.restrictScalars (T.B.Oc j w) := by
    rw [hrs, hEGK]
  have hEB : F.sup (fun i => (BK i).restrictScalars (T.B.Oc j w)) = B'.restrictScalars (T.B.Oc j w) := by
    rw [hrs, hEBK]
  have hindO : F.SupIndep (fun i => (GK i).restrictScalars (T.B.Oc j w) ⊔ (BK i).restrictScalars (T.B.Oc j w)) := by
    simp only [← Submodule.restrictScalars_sup]
    rw [Finset.supIndep_iff_disjoint_erase] at hindGB ⊢
    intro i hi
    rw [hrs]
    exact Submodule.disjoint_def.2 fun x hx hx' => Submodule.disjoint_def.1 (hindGB i hi) x hx hx'
  have hdisO : ∀ i ∈ F, Disjoint ((GK i).restrictScalars (T.B.Oc j w)) ((BK i).restrictScalars (T.B.Oc j w)) :=
    fun i hi => Submodule.disjoint_def.2 fun x hx hx' => Submodule.disjoint_def.1 (hdisGB i hi) x hx hx'
  have hLle : ∀ i ∈ F, lO T i ≤ (GK i).restrictScalars (T.B.Oc j w) ⊔ (BK i).restrictScalars (T.B.Oc j w) := by
    intro i _ z hz
    haveI := RingHomInvPair.of_ringEquiv (T.phO j w i.1 i.2)
    unfold lO at hz
    obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hz
    have hy : y ∈ D.nd.eigSum i.1 ↑(D.nd.Zgood i.1) ⊔ D.nd.eigSum i.1 (↑(D.nd.Zgood i.1))ᶜ := by
      rw [GlobalTheory.T.goodEigSum_sup_compl_eigSum_eq_top D i.1 (zrat_loc i.2 hZ) (hSP i.1 i.2)]; exact Submodule.mem_top
    obtain ⟨a, ha, c, hc', e⟩ := Submodule.mem_sup.1 hy
    rw [← Submodule.restrictScalars_sup, Submodule.restrictScalars_mem, psiO_apply, ← e, map_add]
    exact Submodule.add_mem_sup ((mem_gK T i _ _).2 ⟨a, ha, rfl⟩) ((mem_gK T i _ _).2 ⟨c, hc', rfl⟩)
  have hEL : F.sup (lO T) = latC T.B j w := by
    ext y
    rw [Finset.sup_eq_iSup, Submodule.mem_iSup_finset_iff_exists_sum]
    change _ ↔ y ∈ latLoc T.B j w
    rw [GlobalTheory.T.integralFormLattice_eq_sum_localised_lattices D M T j w h1 h2 hw hstd hlat y]
    constructor
    · rintro ⟨μ, hμ⟩
      have hch : ∀ i : {i // i ∈ D.nd.locs j w}, ∃ z ∈ D.nd.MtIn i.1, T.Psi j w i.1 i.2 z = μ i := fun i => by
        haveI := RingHomInvPair.of_ringEquiv (T.phO j w i.1 i.2)
        obtain ⟨z, hz, e⟩ := Submodule.mem_map.1 (μ i).2
        exact ⟨z, hz, e⟩
      choose zf hzf hzf' using hch
      refine ⟨fun i => if h : i ∈ D.nd.locs j w then zf ⟨i, h⟩ else 0, fun i => ?_, ?_⟩
      · dsimp only
        by_cases h : i ∈ D.nd.locs j w
        · rw [dif_pos h]; exact hzf ⟨i, h⟩
        · rw [dif_neg h]; exact Submodule.zero_mem _
      · rw [← hμ]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [dif_pos i.2]
        exact (hzf' i).symm
    · rintro ⟨z, hz, rfl⟩
      refine ⟨fun i => ⟨T.Psi j w i.1 i.2 (z i.1), ?_⟩, rfl⟩
      haveI := RingHomInvPair.of_ringEquiv (T.phO j w i.1 i.2)
      exact Submodule.mem_map_of_mem (f := psiO T i.2) (hz i.1)
  have asum : qLen (F.sup (fun i => (GK i).restrictScalars (T.B.Oc j w))) (F.sup (lO T))
      (F.sup (fun i => (BK i).restrictScalars (T.B.Oc j w))) =
      ∑ i ∈ F, qLen ((GK i).restrictScalars (T.B.Oc j w)) (lO T i) ((BK i).restrictScalars (T.B.Oc j w)) :=
    GlobalTheory.T.congruenceLength_finset_sup_eq_sum (T.B.Oc j w) (T.B.V j w) _ F (lO T) (fun i => (GK i).restrictScalars (T.B.Oc j w))
      (fun i => (BK i).restrictScalars (T.B.Oc j w)) hindO hdisO hLle
  rw [← hEG, ← hEB, ← hEL, asum] at hglob
  rw [hglob, ← Finset.sum_attach (D.nd.locs j w) D.nd.etaLoc, ← hF, ENat.toNat_sum hfin, Nat.cast_sum,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => etaLoc_eq_loc T i
end GlobalTheory.EtaJoinSum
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
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (M : MtFam D) (T : NormalizedLocalCompatibility D M) (j : ℕ) (w : D.what₂.places.Pl), 1 ≤ j → j ≤ D.R.m → D.what₂.muAt w ≠ D.what₂.mu0 → HeckeStdTw T.B → LatStable T.B j w → ZRat D (D.what₂.muTw w) j → (∀ i ∈ D.nd.locs j w, SpecPr D i) → D.what₂.etaJ j w = etaRat D (D.what₂.muTw w) j w := by
  first | exact @GlobalTheory.EtaJoinSum.sum_etaLoc_eq_etaRat | exact GlobalTheory.EtaJoinSum.sum_etaLoc_eq_etaRat | (intros; apply GlobalTheory.EtaJoinSum.sum_etaLoc_eq_etaRat <;> assumption)
