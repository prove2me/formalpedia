-- Prove2me | solution 1 for GlobalTheory.St.G.ColLevel.act_frame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:35:29.300714+00:00
-- url     : https://prove2.me/submissions/f6157eaf-514d-45fc-b817-b6da94d2e99c

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
import Theorems.hex_1f.hex_92.Thm_GlobalTheory_St_G_ColLevel_fmat_Lf
import Theorems.hex_cb.hex_5d.Thm_GlobalTheory_St_G_ColLevel_mem_mL
import Theorems.hex_82.hex_06.Thm_P2M_GlobalTheory_St_G_ColLevel_embA_sub__63c568f596b7
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
variable {X u wt ιA}
theorem solution {Fr : FrQ D wt} (hL : FrLink X u wt ιA Fr) {h : X.B.I.Gf} (hhK : h ∈ X.B.I.Kset)
    {M : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] Ad D.host.F)}
    (hrep : ∀ x, X.B.I.fmat h *ᵥ embA X wt ιA x = embA X wt ιA (M *ᵥ x)) (i : Fin D.R.k) :
    ∃ l ∈ X.B.I.Lf, (X.B.I.fmat h - 1) *ᵥ (X.B.I.fmat (X.xu u) *ᵥ X.bw i) =
      embA X wt ιA ((M - 1) *ᵥ Fr.b i) - (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • l := by
  obtain ⟨l, hl, e⟩ := (mem_mL _).1 (hL.2.1 i)
  have e' : X.B.I.fmat (X.xu u) *ᵥ X.bw i = embA X wt ιA (Fr.b i) -
      (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • l := by rw [← e]; abel
  refine ⟨X.B.I.fmat h *ᵥ l - l, X.B.I.Lf.sub_mem (fmat_Lf hhK hl) hl, ?_⟩
  rw [e', Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, embA_sub',
    Matrix.mulVec_sub, hrep, Matrix.mulVec_smul, smul_sub]
  abel
