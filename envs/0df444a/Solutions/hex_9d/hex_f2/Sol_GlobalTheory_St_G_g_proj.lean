-- Prove2me | solution 1 for GlobalTheory.St.G.g_proj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:04:16.946144+00:00
-- url     : https://prove2.me/submissions/ebcb5921-38d7-4fcb-8a40-9cf8d9831b4b

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_c3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumns
import Theorems.hex_af.hex_f0.Thm_Formalism_BasicNotions_D7_T_modEq_of_dvd
import Theorems.hex_45.hex_72.Thm_Formalism_BasicNotions_D7_gg_dvd_modT
import Theorems.hex_09.hex_f4.Thm_Formalism_L2_SG_PoincareInHH_Cut_hAlin_apply
import Theorems.hex_a9.hex_11.Thm_GlobalTheory_St_G_Proj_T_pc_Lf
import Theorems.hex_8e.hex_3b.Thm_GlobalTheory_St_G_Proj_T_pc_sub_mem
import Theorems.hex_0b.hex_e4.Thm_GlobalTheory_St_G_Proj_frame_expand
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_St_G_Proj_orthogonalProjection_anisotropic_eq_zero
import Theorems.hex_d9.hex_18.Thm_GlobalTheory_St_G_Proj_pc_apply
import Theorems.hex_cd.hex_22.Thm_GlobalTheory_St_G_Proj_pc_e
import Theorems.hex_3a.hex_f1.Thm_GlobalTheory_St_G_Proj_pc_f
import Theorems.hex_0f.hex_59.Thm_GlobalTheory_T_adelicColumnLattice_eq_spanPart_transportedFrame
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_T_columnWittFrame_basis_blockGram
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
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
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → ∃ (c : ℕ) (p : VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] VA X.B.I), c ≡ 1 [MOD X.B.g] ∧ (∀ y, ∃ x, p y = embA X wt ιA x) ∧ (∀ x, p (embA X wt ιA x) = embA X wt ιA x) ∧ (∀ y ∈ X.B.I.Lf, (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y ∈ X.B.I.Lf) ∧ (∀ a, p (incl X.B.I (X.eR a)) = 0 ∧ p (incl X.B.I (X.fR a)) = 0) ∧ p (incl X.B.I (X.zR u)) = 0 ∧ ∀ y ∈ X.B.I.Lf, (∀ a, InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.eR a)) y • incl X.B.I (X.fR a)) ∧ InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.fR a)) y • incl X.B.I (X.eR a))) → InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.zR u)) y • incl X.B.I (X.zR u)) → (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y - y ∈ mL X.B.I X.B.g := by
  intro D X u wt ιA hW hI
  obtain ⟨Q, Qi, G', hQ, -, hq, he, hf, hz, -, -⟩ := GlobalTheory.T.columnWittFrame_basis_blockGram D X u wt hW
  obtain ⟨-, -, -, hef, hzq, -⟩ := GlobalTheory.T.adelicColumnLattice_eq_spanPart_transportedFrame D X u wt ιA hW hI
  have hfix : ∀ x, Proj.pc X u (embA X wt ιA x) = embA X wt ιA x := fun x => by
    rw [Proj.pc_apply, Formalism.L2.SG.Pf.Level.prA_fix X _ (fun a => (hef x a).1) (fun a => (hef x a).2), hzq]
    simp
  have hT : (D.mem u).A.T ≡ 1 [MOD X.B.g] := by
    rw [X.g_eq]
    exact D.T_modEq_of_dvd u (dvd_trans (dvd_pow_self _ two_ne_zero) D.gg_dvd_modT)
  refine ⟨(D.mem u).A.T, Proj.pc X u, hT, ?_, hfix, Proj.T_pc_Lf X u,
    fun a => ⟨Proj.pc_e X u a, Proj.pc_f X u a⟩, Proj.orthogonalProjection_anisotropic_eq_zero X u, ?_⟩
  · intro y
    obtain ⟨w, s, t, r, rfl⟩ := Proj.frame_expand X u wt Q Qi hQ hq he hf hz y
    refine ⟨fun j => ιA (w j), ?_⟩
    have hqj : ∀ j, Proj.pc X u (qA X wt j) = qA X wt j := fun j => by
      have h := hfix (Pi.single j 1)
      have e : embA X wt ιA (Pi.single j 1) = qA X wt j := by
        simp [embA, Pi.single_apply]
      rwa [e] at h
    simp only [map_add, map_sum, map_smul, Proj.pc_e, Proj.pc_f, Proj.orthogonalProjection_anisotropic_eq_zero, hqj, smul_zero,
      Finset.sum_const_zero, add_zero]
    simp [embA]
  · intro y hy h1 h2
    exact Proj.T_pc_sub_mem X u hT hy h1 h2
