-- Prove2me | solution 1 for GlobalTheory.UnitriTuple.unitri_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:44:08.197136+00:00
-- url     : https://prove2.me/submissions/7f6fce83-dde3-4a86-89d0-dbf779c80791

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilpotentOfStrict
import Definitions.hex_12.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularColumnOpsPreserveHaarTuplesHermitia
import Theorems.hex_ac.hex_2d.Thm_GlobalTheory_UnitriTuple_exists_compactOpen
import Theorems.hex_3c.hex_bd.Thm_GlobalTheory_UnitriTuple_map_add_nilpotent_of_compactOpen
import Theorems.hex_d4.hex_bb.Thm_GlobalTheory_UnitriTuple_sub_one_pow
import Theorems.hex_27.hex_1c.Thm_GlobalTheory_UnitriTuple_colOp_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c3.hex_1e.Thm_GlobalTheory_AdelicUnitaryTop_continuous_sigR
import Theorems.hex_22.hex_9e.Thm_GlobalTheory_UnitriHaar_map_add_nilpotent
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.UnitriTuple
open GlobalTheory.GaugeEx
namespace GlobalTheory.UnitriTuple
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (a : ℕ) (u : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)), (∀ i, u i i = 1) → (∀ i j, j < i → u i j = 0) → (∀ μ : Measure (Fin a → Fin n → Fv F v ⊗[F] E), μ.IsAddHaarMeasure → μ.map (fun X b => ∑ c, u c b • X c) = μ) ∧ ∀ ν : Measure (HermR (Fv F v) σ a), ν.IsAddHaarMeasure → ∀ φ : HermR (Fv F v) σ a → HermR (Fv F v) σ a, (∀ S, (φ S : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) = (u.map (sigR (Fv F v) σ)).transpose * (S : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) * u) → ν.map φ = ν := by
  intro F E _ _ _ _ _ σ _ n J _ v a u h1 h0
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  refine ⟨fun μ hμ => ?_, fun ν hν φ hφ => ?_⟩
  · let N := colOp (n := n) (u - 1)
    have hN : IsNilpotent N := ⟨a, LinearMap.ext fun X => funext fun b => by
      rw [colOp_pow, sub_one_pow u h1 h0]; simp⟩
    have hN' : IsNilpotent (N.restrictScalars (Fv F v) : Module.End (Fv F v) _) := by
      obtain ⟨m, hm⟩ := hN
      refine ⟨m, LinearMap.ext fun x => ?_⟩
      have := LinearMap.congr_fun hm x
      rw [Module.End.pow_apply] at this ⊢
      exact this
    have h2 := GlobalTheory.UnitriHaar.map_add_nilpotent μ _ hN'
    have hx : (fun (X : Fin a → Fin n → Fv F v ⊗[F] E) b => ∑ c, u c b • X c) =
        fun X => X + N.restrictScalars (Fv F v) X := by
      funext X b
      change _ = X b + ∑ c, (u - 1) c b • X c
      simp [sub_smul, Finset.sum_sub_distrib, Matrix.one_apply]
    rw [hx]; exact h2
  · have hTR : IsTopologicalRing (Fv F v) := inferInstance
    let Ev := Fv F v ⊗[F] E
    have : LocallyCompactSpace (Matrix (Fin a) (Fin a) Ev) :=
      inferInstanceAs (LocallyCompactSpace (Fin a → Fin a → Ev))
    have : SecondCountableTopology (Matrix (Fin a) (Fin a) Ev) :=
      inferInstanceAs (SecondCountableTopology (Fin a → Fin a → Ev))
    have : BorelSpace (HermR (Fv F v) σ a) := ⟨rfl⟩
    have hc : IsClosed (HermR (Fv F v) σ a : Set (Matrix (Fin a) (Fin a) Ev)) := by
      have : (HermR (Fv F v) σ a : Set (Matrix (Fin a) (Fin a) Ev)) =
          ⋂ i, ⋂ j, {S | sigR (Fv F v) σ (S j i) = S i j} := by
        ext S
        simp only [Set.mem_iInter, Set.mem_setOf_eq]
        rfl
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
      · exact (GlobalTheory.AdelicUnitaryTop.continuous_sigR (Fv F v) σ).comp (continuous_id.matrix_elem j i)
      · exact continuous_id.matrix_elem i j
    have : LocallyCompactSpace (HermR (Fv F v) σ a) :=
      hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
    have : SecondCountableTopology (HermR (Fv F v) σ a) :=
      hc.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
    obtain ⟨K₀, hK₀o, hK₀c⟩ := exists_compactOpen (Fv F v) (Fin a → Fin a → Ev)
    let K : AddSubgroup (HermR (Fv F v) σ a) :=
      AddSubgroup.comap (HermR (Fv F v) σ a).subtype K₀
    have hKo : IsOpen (K : Set (HermR (Fv F v) σ a)) := hK₀o.preimage continuous_subtype_val
    have hKc : IsCompact (K : Set (HermR (Fv F v) σ a)) :=
      hc.isClosedEmbedding_subtypeVal.isCompact_preimage hK₀c
    set A : Matrix (Fin a) (Fin a) Ev := (u.map (sigR (Fv F v) σ)).transpose with hA
    have hS1 : ∀ i, (u.map (sigR (Fv F v) σ)) i i = 1 := fun i => by simp [h1]
    have hS0 : ∀ i j, j < i → (u.map (sigR (Fv F v) σ)) i j = 0 := fun i j h => by simp [h0 i j h]
    have hAn : (A - 1) ^ a = 0 := by
      have := sub_one_pow _ hS1 hS0
      have h3 : A - 1 = (u.map (sigR (Fv F v) σ) - 1).transpose := by
        rw [Matrix.transpose_sub, Matrix.transpose_one]
      rw [h3, ← Matrix.transpose_pow, this, Matrix.transpose_zero]
    have hun : (u - 1) ^ a = 0 := sub_one_pow u h1 h0
    let La : Module.End Ev (Matrix (Fin a) (Fin a) Ev) := LinearMap.mulLeft Ev A
    let Ru : Module.End Ev (Matrix (Fin a) (Fin a) Ev) := LinearMap.mulRight Ev u
    have hLR : Commute La Ru := LinearMap.commute_mulLeft_right A u
    have hLn : IsNilpotent (La - 1) := by
      have : La - 1 = LinearMap.mulLeft Ev (A - 1) := by
        ext1 S; simp [La, sub_mul]
      rw [this]
      exact ⟨a, by rw [LinearMap.pow_mulLeft, hAn, LinearMap.mulLeft_zero_eq_zero]⟩
    have hRn : IsNilpotent (Ru - 1) := by
      have : Ru - 1 = LinearMap.mulRight Ev (u - 1) := by
        ext1 S; simp [Ru, mul_sub]
      rw [this]
      exact ⟨a, by rw [LinearMap.pow_mulRight, hun, LinearMap.mulRight_zero_eq_zero]⟩
    have hTn : IsNilpotent (La * Ru - 1) := by
      have : La * Ru - 1 = (La - 1) * Ru + (Ru - 1) := by noncomm_ring
      rw [this]
      have c1 : Commute (La - 1) Ru := hLR.sub_left (Commute.one_left _)
      have c2 : Commute ((La - 1) * Ru) (Ru - 1) :=
        Commute.mul_left (c1.sub_right (Commute.one_right _))
          ((Commute.refl Ru).sub_right (Commute.one_right _))
      exact c2.isNilpotent_add (c1.isNilpotent_mul_right hLn) hRn
    have hadd : ∀ S S', φ (S + S') = φ S + φ S' := fun S S' => Subtype.ext (by
      rw [AddSubgroup.coe_add, hφ, hφ, hφ, AddSubgroup.coe_add, mul_add, add_mul])
    let N₀ : HermR (Fv F v) σ a →+ HermR (Fv F v) σ a :=
      AddMonoidHom.mk' (fun S => φ S - S) fun S S' => by rw [hadd]; abel
    let N : Module.End ℤ (HermR (Fv F v) σ a) := N₀.toIntLinearMap
    have hNa : ∀ S, ((N S : HermR (Fv F v) σ a) : Matrix (Fin a) (Fin a) Ev) =
        (La * Ru - 1) (S : Matrix (Fin a) (Fin a) Ev) := fun S => by
      change ((φ S - S : HermR (Fv F v) σ a) : Matrix (Fin a) (Fin a) Ev) = _
      rw [AddSubgroup.coe_sub, hφ]
      simp [La, Ru, mul_assoc]
    have hNp : ∀ (j : ℕ) S, (((N ^ j) S : HermR (Fv F v) σ a) : Matrix (Fin a) (Fin a) Ev) =
        ((La * Ru - 1) ^ j) (S : Matrix (Fin a) (Fin a) Ev) := fun j => by
      induction j with
      | zero => intro S; simp
      | succ j ih =>
        intro S
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hNa, ih]
    have hN : IsNilpotent N := by
      obtain ⟨m, hm⟩ := hTn
      refine ⟨m, LinearMap.ext fun S => Subtype.ext ?_⟩
      rw [hNp, hm]; rfl
    have hNc : Continuous N := by
      refine continuous_induced_rng.2 ?_
      have : (Subtype.val ∘ ⇑N) = fun S : HermR (Fv F v) σ a =>
          A * (S : Matrix (Fin a) (Fin a) Ev) * u - (S : Matrix (Fin a) (Fin a) Ev) :=
        funext fun S => by
          change ((N S : HermR (Fv F v) σ a) : Matrix (Fin a) (Fin a) Ev) = _
          rw [hNa]; simp [La, Ru, mul_assoc]
      rw [this]
      exact ((continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const).sub
        continuous_subtype_val
    have h2 := map_add_nilpotent_of_compactOpen ν K hKo hKc N hNc hN
    have hx : φ = fun S => S + N S := funext fun S => by
      change φ S = S + (φ S - S); abel
    rw [hx]; exact h2
end GlobalTheory.UnitriTuple
