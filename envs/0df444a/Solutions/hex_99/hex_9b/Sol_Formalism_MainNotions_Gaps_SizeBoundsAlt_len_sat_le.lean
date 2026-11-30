-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.len_sat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:49:12.46888+00:00
-- url     : https://prove2.me/submissions/97b8c1dd-25ad-41ff-8a9f-c6c9d744e0a4

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_8f.hex_39.Thm_Formalism_LatticeIndexTer_lattice_has_basis
import Theorems.hex_c9.hex_14.Thm_Formalism_LatticeIndexTer_lattice_index_eq_det_valuation
import Theorems.hex_7f.hex_21.Thm_Formalism_LatticeIndexTer_lattice_quotient_finite
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
open Module
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution {R F : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Algebra R F]
    [IsFractionRing R F] {V1 : Type} [AddCommGroup V1] [Module F V1] [Module R V1] [IsScalarTower R F V1]
    (M1 : Submodule R V1) (hfg : M1.FG) {ρ : ℕ} (z : Fin ρ → V1) (hz : ∀ k, z k ∈ M1)
    (hli : LinearIndependent F z) (Z : Submodule R V1) (hZ1 : Submodule.span R (Set.range z) ≤ Z)
    (φ : Fin ρ → V1 →ₗ[F] F) (hφ : ∀ i, ∀ f ∈ M1, φ i f ∈ Set.range (algebraMap R F)) (r : R)
    (hr : algebraMap R F r = (Matrix.of fun i k => φ i (z k)).det) :
    Module.length R (↥(M1 ⊓ (Submodule.span F (Set.range z)).restrictScalars R) ⧸
      Z.comap (M1 ⊓ (Submodule.span F (Set.range z)).restrictScalars R).subtype) ≤
      IsDiscreteValuationRing.addVal R r := by
  classical
  by_cases ha : r = 0
  · rw [ha, IsDiscreteValuationRing.addVal_zero]; exact le_top
  set Zsat : Submodule R V1 := M1 ⊓ (Submodule.span F (Set.range z)).restrictScalars R with hZsat
  let U : Submodule F V1 := Submodule.span F (Set.range z)
  let bz : Basis (Fin ρ) F U := Basis.span hli
  have hbz : ∀ k, ((bz k : U) : V1) = z k := fun k => congrArg Subtype.val (Basis.span_apply hli k)
  have : FiniteDimensional F U := Module.Finite.of_basis bz
  have hfr : finrank F U = ρ := by rw [finrank_eq_card_basis bz]; simp
  let ι : U →ₗ[R] V1 := U.subtype.restrictScalars R
  have hι : Function.Injective ι := Subtype.val_injective
  let S : Submodule R U := M1.comap ι
  let T : Submodule R U := Submodule.span R (Set.range bz)
  have hTS : T ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show ((bz k : U) : V1) ∈ M1
    rw [hbz]; exact hz k
  have hTlat : Formalism.LatticeIndexTer.IsLat R F U T := by
    refine ⟨Submodule.fg_span (Set.finite_range _), ?_⟩
    rw [eq_top_iff, ← bz.span_eq]
    exact Submodule.span_mono Submodule.subset_span
  have hSlat : Formalism.LatticeIndexTer.IsLat R F U S := by
    refine ⟨?_, ?_⟩
    · apply Submodule.fg_of_fg_map_injective ι hι
      exact hfg.of_le (Submodule.map_comap_le _ _)
    · rw [eq_top_iff, ← hTlat.2]
      exact Submodule.span_mono hTS
  obtain ⟨w0, hw0⟩ := Formalism.LatticeIndexTer.lattice_has_basis R F U S hSlat
  let w : Basis (Fin ρ) F U := w0.reindex (finCongr hfr)
  have hw : S = Submodule.span R (Set.range w) := by
    rw [Basis.range_reindex]; exact hw0
  have hwM : ∀ l, ((w l : U) : V1) ∈ M1 := by
    intro l
    have : w l ∈ S := by rw [hw]; exact Submodule.subset_span ⟨l, rfl⟩
    exact this

  have hint : ∀ l i, ∃ c : R, algebraMap R F c = φ i ((w l : U) : V1) := fun l i => hφ i _ (hwM l)
  choose W0 hW0 using hint
  let Wm : Matrix (Fin ρ) (Fin ρ) R := Matrix.of fun i l => W0 l i
  let C : Matrix (Fin ρ) (Fin ρ) F :=
    LinearMap.toMatrix bz w ((LinearEquiv.refl F U : U ≃ₗ[F] U) : U →ₗ[F] U)
  have hprod : (Matrix.of fun i k => φ i (z k)) = (algebraMap R F).mapMatrix Wm * C := by
    ext i k
    rw [Matrix.mul_apply]
    have h1 : z k = ∑ l, w.repr (bz k) l • ((w l : U) : V1) := by
      have h := congrArg U.subtype (w.sum_repr (bz k))
      rw [map_sum] at h
      rw [← hbz k]
      simpa using h.symm
    simp only [Matrix.of_apply]
    rw [h1]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [C, Wm, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      LinearMap.toMatrix_apply, hW0]
    simp [mul_comm]
  have hdetprod : (Matrix.of fun i k => φ i (z k)).det = algebraMap R F Wm.det * C.det := by
    rw [hprod, Matrix.det_mul, ← RingHom.map_det]
  have hinj := IsFractionRing.injective R F
  have haK : algebraMap R F r ≠ 0 := fun h => ha (hinj (by rw [h, map_zero]))
  have hC0 : C.det ≠ 0 := by
    intro h
    apply haK
    rw [hr, hdetprod, h]; simp
  obtain ⟨a1, b1, hb1, hab⟩ := IsFractionRing.div_surjective (A := R) C.det
  have hb10 : b1 ≠ 0 := nonZeroDivisors.ne_zero hb1
  have hb1K : algebraMap R F b1 ≠ 0 := fun h => hb10 (hinj (by rw [h, map_zero]))
  have ha1eq : algebraMap R F a1 = C.det * algebraMap R F b1 := by
    rw [← hab]; field_simp
  have ha10 : a1 ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha1eq
    exact (mul_ne_zero hC0 hb1K) ha1eq.symm
  have hidx := Formalism.LatticeIndexTer.lattice_index_eq_det_valuation R F U U (Fin ρ) bz w (LinearEquiv.refl F U) a1 b1 ha10 hb10 ha1eq
  have hmapid : (Submodule.span R (Set.range bz)).map
      (((LinearEquiv.refl F U : U ≃ₗ[F] U) : U →ₗ[F] U).restrictScalars R) = T := by
    ext x; simp [T]
  rw [hmapid, ← hw] at hidx

  have hrel : r * b1 = Wm.det * a1 := by
    apply hinj
    rw [map_mul, map_mul, hr, hdetprod, ha1eq]; ring
  have hW0ne : Wm.det ≠ 0 := by
    rintro h
    rw [h] at hrel
    simp at hrel
    rcases hrel with h | h
    · exact ha h
    · exact hb10 h
  have hv : ∀ x : R, x ≠ 0 → IsDiscreteValuationRing.addVal R x ≠ ⊤ := by
    intro x hx h
    exact hx (IsDiscreteValuationRing.addVal_eq_top_iff.1 h)
  have hval : (IsDiscreteValuationRing.addVal R r).toNat + (IsDiscreteValuationRing.addVal R b1).toNat =
      (IsDiscreteValuationRing.addVal R Wm.det).toNat + (IsDiscreteValuationRing.addVal R a1).toNat := by
    have := congrArg (fun x => (IsDiscreteValuationRing.addVal R x).toNat) hrel
    simp only [IsDiscreteValuationRing.addVal_mul] at this
    rw [ENat.toNat_add (hv _ ha) (hv _ hb10), ENat.toNat_add (hv _ hW0ne) (hv _ ha10)] at this
    exact this

  have hfin : Formalism.LatticeIndexTer.qlen R U S T ≠ ⊤ := Formalism.LatticeIndexTer.lattice_quotient_finite R F U S T hSlat hTlat
  have hzero : Formalism.LatticeIndexTer.qlen R U T S = 0 := by
    unfold Formalism.LatticeIndexTer.qlen
    rw [Submodule.comap_subtype_eq_top.2 hTS]
    exact Module.length_eq_zero

  let g : S →ₗ[R] Zsat := LinearMap.codRestrict Zsat (ι ∘ₗ S.subtype) (fun x => ⟨x.2, x.1.2⟩)
  have hgT : T.comap S.subtype ≤ (Z.comap Zsat.subtype).comap g := by
    intro x hx
    have hTZ : T.map ι ≤ Z := by
      rw [Submodule.map_span_le]
      rintro _ ⟨k, rfl⟩
      show ((bz k : U) : V1) ∈ Z
      rw [hbz]; exact hZ1 (Submodule.subset_span ⟨k, rfl⟩)
    exact hTZ ⟨x.1, hx, rfl⟩
  have hsurj : Function.Surjective (Submodule.mapQ _ _ g hgT) := by
    intro y
    induction y using Submodule.Quotient.induction_on with | H y => ?_
    refine ⟨Submodule.Quotient.mk ⟨⟨y.1, y.2.2⟩, y.2.1⟩, ?_⟩
    rfl
  have hle : Module.length R (↥Zsat ⧸ Z.comap Zsat.subtype) ≤ Formalism.LatticeIndexTer.qlen R U S T :=
    Module.length_le_of_surjective _ hsurj
  refine hle.trans ?_
  rw [← ENat.natCast_toNat hfin, ← ENat.natCast_toNat (hv _ ha)]
  unfold Formalism.LatticeIndexTer.idx at hidx
  rw [hzero] at hidx
  simp only [ENat.toNat_zero, Nat.cast_zero, sub_zero] at hidx
  have : (Formalism.LatticeIndexTer.qlen R U S T).toNat ≤ (IsDiscreteValuationRing.addVal R r).toNat := by omega
  exact_mod_cast this
end Formalism.MainNotions.Gaps.SizeBoundsAlt
