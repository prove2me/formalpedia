-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.glueExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:32.825619+00:00
-- url     : https://prove2.me/submissions/3381dd2c-4459-42e2-87b6-65920a1a4f46

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Theorems.hex_ac.hex_0c.Thm_Formalism_L2_GenusGluing_Gen_glueU_val
import Theorems.hex_f3.hex_a0.Thm_Formalism_L2_GenusGluing_Gen_glueU_mem
import Theorems.hex_84.hex_93.Thm_Formalism_L2_GenusGluing_Gen_glue_smul_zero
import Theorems.hex_86.hex_2f.Thm_Formalism_L2_GenusGluing_Gen_glue_smul_same
import Theorems.hex_e8.hex_c6.Thm_Formalism_L2_GenusGluing_Gen_eP_congr
import Theorems.hex_26.hex_a1.Thm_Formalism_L2_GenusGluing_Gen_eP_false
import Theorems.hex_d1.hex_15.Thm_Formalism_L2_GenusGluing_Gen_sigR_eP
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : IdemCalc → GlueExists := by
  intro hI F E _ _ _ _ _ _ hc n T γ
  classical
  have hmul : ∀ P Q : HeightOneSpectrum (𝓞 F) → Prop, eP E P * eP E Q = eP E (fun v => P v ∧ Q v) :=
    (hI F E).2.1
  have hAt : ∀ v : HeightOneSpectrum (𝓞 F), eAt E v = eP E (fun w => w = v) := fun v => rfl
  suffices key : ∃ y ∈ UAd hc n,
      (∀ v ∈ T, eAt E v • ((y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        eAt E v • ((Formalism.UG.bc (iA F E) ((γ v : GL (Fin n) E)⁻¹) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :
          Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) ∧
      eP E (fun v => v ∉ T) • ((y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        eP E (fun v => v ∉ T) • (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) by
    obtain ⟨y, hy, h1, h2⟩ := key
    refine ⟨y⁻¹, inv_mem hy, ?_, ?_⟩
    · intro v hv; rw [inv_inv]; exact h1 v hv
    · rw [inv_inv]; exact h2
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun v hv => absurd hv (Finset.notMem_empty v), rfl⟩
  | insert v T hv ih =>
    obtain ⟨y, hy, h1, h2⟩ := ih
    have hgU : Formalism.UG.bc (iA F E) ((γ v : GL (Fin n) E)⁻¹) ∈ UAd hc n := (ratIn hc n (γ v)⁻¹).2
    have hev : eAt E v * eAt E v = eAt E v := by
      rw [hAt, hmul]; exact eP_congr (fun u => and_self_iff)
    have hσ : Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af F) (eAt E v) = eAt E v := sigR_eP hc _
    have hJ : (1 : Matrix (Fin n) (Fin n) E).map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F)) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    have hgU' : Formalism.UG.bc (iA F E) ((γ v : GL (Fin n) E)⁻¹) ∈
        Formalism.UG.UJ (Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af F)) (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
      have h := hgU
      change _ ∈ Formalism.UG.UJ (Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af F))
        ((1 : Matrix (Fin n) (Fin n) E).map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F))) at h
      rwa [hJ] at h
    have hzU : glueU hev (Formalism.UG.bc (iA F E) ((γ v : GL (Fin n) E)⁻¹)) ∈ UAd hc n := by
      change _ ∈ Formalism.UG.UJ (Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af F))
        ((1 : Matrix (Fin n) (Fin n) E).map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F)))
      rw [hJ]
      exact glueU_mem _ hev hσ hgU'
    refine ⟨glueU hev (Formalism.UG.bc (iA F E) ((γ v : GL (Fin n) E)⁻¹)) * y, mul_mem hzU hy, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with hwv | hw
      · rw [hwv, Units.val_mul, glueU_val, glue_smul_same hev]
        have hvT : eAt E v * eP E (fun u => u ∉ T) = eAt E v := by
          rw [hAt, hmul]
          exact eP_congr (fun u => ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact hv⟩⟩)
        have hy1 : eAt E v • ((y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
            eAt E v • (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
          calc eAt E v • ((y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
              = (eAt E v * eP E (fun u => u ∉ T)) • ((y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :
                  Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by rw [hvT]
            _ = eAt E v • (eP E (fun u => u ∉ T) • ((y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :
                  Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) := by rw [smul_smul]
            _ = eAt E v • (eP E (fun u => u ∉ T) • (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) := by rw [h2]
            _ = eAt E v • (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by rw [smul_smul, hvT]
        rw [← Matrix.mul_smul, hy1, Matrix.mul_smul, Matrix.mul_one]
      · have hwv : w ≠ v := fun h => hv (h ▸ hw)
        have h0 : eAt E w * eAt E v = 0 := by
          rw [hAt w, hAt v, hmul, ← eP_false]
          exact eP_congr (fun u => ⟨fun h => hwv (h.1.symm.trans h.2), False.elim⟩)
        rw [Units.val_mul, glueU_val, glue_smul_zero h0]
        exact h1 w hw
    · have hf0 : eP E (fun u => u ∉ insert v T) * eAt E v = 0 := by
        rw [hAt v, hmul, ← eP_false]
        exact eP_congr (fun u => ⟨fun h => h.1 (by rw [h.2]; exact Finset.mem_insert_self v T), False.elim⟩)
      have hff : eP E (fun u => u ∉ insert v T) * eP E (fun u => u ∉ T) = eP E (fun u => u ∉ insert v T) := by
        rw [hmul]
        exact eP_congr (fun u => ⟨fun h => h.1, fun h => ⟨h, fun hu => h (Finset.mem_insert_of_mem hu)⟩⟩)
      rw [Units.val_mul, glueU_val, glue_smul_zero hf0]
      calc eP E (fun u => u ∉ insert v T) • ((y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :
            Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
          = (eP E (fun u => u ∉ insert v T) * eP E (fun u => u ∉ T)) • ((y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :
              Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by rw [hff]
        _ = eP E (fun u => u ∉ insert v T) • (eP E (fun u => u ∉ T) • ((y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :
              Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) := by rw [smul_smul]
        _ = eP E (fun u => u ∉ insert v T) • (eP E (fun u => u ∉ T) • (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) := by
              rw [h2]
        _ = eP E (fun u => u ∉ insert v T) • (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
              rw [smul_smul, hff]
end Formalism.L2.GenusGluing.Gen
