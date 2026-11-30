-- Prove2me | solution 1 for LocMassOrdND.isCompact_Kv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:15.662132+00:00
-- url     : https://prove2.me/submissions/c30009c4-f122-425f-b864-eef59baf6f07

import Definitions.hex_59.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_LatCpt
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
import Theorems.hex_67.hex_e2.Thm_LocMassOrdND_isCompact_units_of
import Theorems.hex_46.hex_d7.Thm_LocMassOrdND_isClosed_HR
import Theorems.hex_70.hex_5f.Thm_LocMassOrdKv_isClosed_Kv
import Theorems.hex_b8.hex_52.Thm_LocMassOrdKv_kv_eq
import Theorems.hex_14.hex_48.Thm_LocMassOrdLat_exists_scale
import Theorems.hex_7a.hex_58.Thm_LocMassOrdLat_isCompact_latLoc
import Theorems.hex_1b.hex_66.Thm_LocMassOrdLat_isOpen_latLoc
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE
import Theorems.hex_76.hex_f2.Thm_LocMassOrdSF_t2_tensor_product


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdND
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix Filter LocMassOrdLat LocMassOrdKv
open scoped TensorProduct Pointwise
attribute [local instance] LocMassOrdSF.finDim_FE LocMassOrdSF.isModTop_tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
namespace LocMassOrdND
theorem _root_.solution (Λ : Set (Fin n → E)) (hSD : IsSDLoc σ J v Λ)
    (hFG : (latLoc (E := E) v Λ).FG) : IsCompact (Formalism.L2.SG.TypedSets.Kv σ J Λ v) := by
  have := LocMassOrdSF.t2_tensor_product (F := F) (E := E) (Fv F v)
  have hLo := isOpen_latLoc σ J v Λ hSD hFG
  have hLc := isCompact_latLoc v Λ hFG
  obtain ⟨t, ht0, ht⟩ := exists_scale v
    (hLo.mem_nhds (Submodule.zero_mem (latLoc (E := E) v Λ)))
    (fun j : Fin n => (Pi.single j 1 : Fin n → Fv F v ⊗[F] E))
  set S : Set (Fin n → Fv F v ⊗[F] E) := t⁻¹ • (latLoc (E := E) v Λ : Set (Fin n → Fv F v ⊗[F] E))
    with hS
  have hSc : IsCompact S := hLc.smul t⁻¹
  let tr : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) ≃ₜ Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) :=
    { toFun := Matrix.transpose
      invFun := Matrix.transpose
      left_inv := fun M => Matrix.transpose_transpose M
      right_inv := fun M => Matrix.transpose_transpose M
      continuous_toFun := continuous_id.matrix_transpose
      continuous_invFun := continuous_id.matrix_transpose }
  set P : Set (Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) :=
    tr ⁻¹' (Set.univ.pi fun _ : Fin n => S : Set (Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) with hP
  have hPc : IsCompact P := tr.isCompact_preimage.mpr (isCompact_univ_pi fun _ => hSc)
  have hcol : ∀ x ∈ Into σ J v Λ,
      ((HA.mat (Fv F v) σ J x : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) _) ∈ P := by
    intro x hx j _
    have h1 := hx _ (ht j)
    rw [Matrix.mulVec_smul, Matrix.mulVec_single_one] at h1
    exact ⟨_, h1, inv_smul_smul₀ ht0 _⟩
  have hC := isCompact_units_of hPc
  have hK'cl : IsClosed (Subtype.val '' (Formalism.L2.SG.TypedSets.Kv σ J Λ v : Set (HR (Fv F v) σ J))) :=
    (isClosed_HR σ J v).isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_Kv σ J v Λ hSD)
  have hsub : Subtype.val '' (Formalism.L2.SG.TypedSets.Kv σ J Λ v : Set (HR (Fv F v) σ J)) ⊆
      {g : GL (Fin n) (Fv F v ⊗[F] E) | (g : Matrix (Fin n) (Fin n) _) ∈ P ∧
        ((g⁻¹ : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) _) ∈ P} := by
    rintro _ ⟨x, hx, rfl⟩
    rw [kv_eq] at hx
    exact ⟨hcol x hx.1, hcol x⁻¹ hx.2⟩
  exact Subtype.isCompact_iff.mpr (hC.of_isClosed_subset hK'cl hsub)
end LocMassOrdND
