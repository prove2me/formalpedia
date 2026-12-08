-- Prove2me | solution 1 for GlobalTheory.StabLat.matInt_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:02:44.773387+00:00
-- url     : https://prove2.me/submissions/f3277de5-78a5-499c-9360-72460dbb8fff

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_c0.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_BorelGL
import Definitions.hex_73.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_LatticeIdealNonzero
import Definitions.hex_3d.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGenB
import Definitions.hex_fc.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ExistsNatLocal
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_b8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeStabilizerConjFiniteAdeleGLIntegral
import Theorems.hex_73.hex_4a.Thm_GlobalTheory_StabLat_intV_sub
import Theorems.hex_db.hex_7d.Thm_GlobalTheory_StabLat_intV_mulVec
import Theorems.hex_f4.hex_ef.Thm_GlobalTheory_StabLat_intV_single
import Theorems.hex_32.hex_8d.Thm_GlobalTheory_StabLat_exists_den_mat
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_StabLat_exists_approx_vec
import Theorems.hex_72.hex_8e.Thm_GlobalTheory_StabLat_emb_mulVec
import Theorems.hex_87.hex_c0.Thm_GlobalTheory_StabLat_mem_lat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.StabLat
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.StabLat
theorem _root_.solution {n : ℕ} (s : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) (γ : GL (Fin n) F)
    (h : ∀ y ∈ lat F s, (γ : Matrix (Fin n) (Fin n) F) *ᵥ y ∈ lat F s) :
    PIW.ClassFinD.MatInt ((s⁻¹ * PIW.ClassFinD.glIncl F n γ * s : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
      Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) := by
  set S : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) := s.val with hS
  set Si : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) := (s⁻¹).val with hSi
  set G : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
    (γ : Matrix (Fin n) (Fin n) F).map (algebraMap F (FiniteAdeleRing (𝓞 F) F)) with hG
  have hA : ((s⁻¹ * PIW.ClassFinD.glIncl F n γ * s : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
      Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) = Si * G * S := by
    rw [Units.val_mul, Units.val_mul]; rfl
  have hSiS : Si * S = 1 := by rw [hSi, hS, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hSSi : S * Si = 1 := by rw [hSi, hS, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hA]
  obtain ⟨N, hN, hNA⟩ := exists_den_mat (Si * G * S)
  obtain ⟨D, hD, hDSi⟩ := exists_den_mat Si
  suffices key : ∀ z, IntV z → IntV ((Si * G * S) *ᵥ z) by
    intro i j
    have := key (Pi.single j (1 : FiniteAdeleRing (𝓞 F) F)) (intV_single j) i
    rw [Matrix.mulVec_single_one] at this
    exact this
  intro z hz
  obtain ⟨f, c, hc, hSz⟩ := exists_approx_vec (S *ᵥ z) (N * D) (Nat.mul_pos hN hD)
  set u : Fin n → FiniteAdeleRing (𝓞 F) F := (D : FiniteAdeleRing (𝓞 F) F) • (Si *ᵥ c) with hu
  have hui : IntV u := by
    rw [hu, ← Matrix.smul_mulVec]
    exact intV_mulVec (fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact hDSi i j) hc
  have hz' : Si *ᵥ emb f = z - (N : FiniteAdeleRing (𝓞 F) F) • u := by
    have e : emb f = S *ᵥ z - ((N * D : ℕ) : FiniteAdeleRing (𝓞 F) F) • c := eq_sub_of_add_eq hSz.symm
    rw [e, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hSiS, Matrix.one_mulVec, Matrix.mulVec_smul, hu,
      Nat.cast_mul, mul_smul]
  have hf : f ∈ lat F s := by
    rw [mem_lat]
    change IntV (Si *ᵥ emb f)
    rw [hz']
    exact intV_sub hz (intV_smul (natCast_mem _ N) hui)
  have hγf := h f hf
  rw [mem_lat, ← emb_mulVec, Matrix.mulVec_mulVec] at hγf
  have hzE : z = Si *ᵥ emb f + (N : FiniteAdeleRing (𝓞 F) F) • u := by rw [hz', sub_add_cancel]
  have e2 : (Si * G * S) *ᵥ z = (Si * G) *ᵥ emb f + ((N : FiniteAdeleRing (𝓞 F) F) • (Si * G * S)) *ᵥ u := by
    rw [hzE, Matrix.mulVec_add, Matrix.mulVec_mulVec, mul_assoc (Si * G), hSSi, mul_one, Matrix.mulVec_smul,
      Matrix.smul_mulVec]
  rw [e2]
  exact intV_add hγf (intV_mulVec (fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact hNA i j) hui)
end GlobalTheory.StabLat
