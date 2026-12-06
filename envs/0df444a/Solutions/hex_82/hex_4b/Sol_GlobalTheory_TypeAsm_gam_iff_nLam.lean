-- Prove2me | solution 1 for GlobalTheory.TypeAsm.gam_iff_nLam
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:17:32.138109+00:00
-- url     : https://prove2.me/submissions/d8d84a01-97fb-4162-86c5-3c667ca8b4ca

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagToFrameOfNonzeroLevelIsotropicEq
import Theorems.hex_74.hex_c3.Thm_GlobalTheory_DegAsm_AdaptInv_inN_of
import Theorems.hex_79.hex_d9.Thm_GlobalTheory_DegAsm_AdaptInv_sameGr_symm
import Theorems.hex_1a.hex_a1.Thm_GlobalTheory_TypeAsm_StabRat_fvec_mapLF
import Theorems.hex_dc.hex_fb.Thm_GlobalTheory_TypeAsm_StabRat_inN_conj
import Theorems.hex_79.hex_db.Thm_GlobalTheory_TypeAsm_StabRat_mem_NLam_iff
import Theorems.hex_4c.hex_94.Thm_GlobalTheory_UnipStab_mem_R
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TypeAsm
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
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TypeAsm
open StabRat GlobalTheory.DegAsm.AdaptInv
theorem solution : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), Std D large₂ → ∀ (t : Formalism.L2.SG.TermOp.GTerm X u u (X.Fu u) (X.Fu u) (Y.what₂ u) (Y.what₂ u)) (N : GlobalTheory.DegCnt.NF (HV D) D.R.rS), AdT t N → ∀ n : (VS D).V ≃ₗ[D.host.E] (VS D).V, n ∈ N.Gam t.lam ↔ (n ∈ NLam t.lam (lf D (X.Fu u)) ∧ t.lin⁻¹ * n * t.lin ∈ NLam t.lam' (lf D (X.Fu u))) := by
  intro D large₂ X Y u _ t N hN n
  obtain ⟨-, h, h'⟩ := hN
  have hiso : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  have hlam : t.lin • t.lam' = t.lam := t.rep.2.2.2.1
  have e1 : N.F.InN (n : (VS D).V →ₗ[D.host.E] (VS D).V) ↔ (F0 X u).InN (n : (VS D).V →ₗ[D.host.E] (VS D).V) :=
    ⟨inN_of (sameGr_symm h) _, inN_of h _⟩
  have e2 : N.F'.InN (n : (VS D).V →ₗ[D.host.E] (VS D).V) ↔ (Ft t).InN (n : (VS D).V →ₗ[D.host.E] (VS D).V) :=
    ⟨inN_of (sameGr_symm h') _, inN_of h' _⟩
  have e3 := inN_conj (F := F0 X u) (G := Ft t) t.lin (fun x y => hiso y x)
    (fvec_mapLF t.lin hiso (lf D (X.Fu u))) n
  have hL : ∀ (Λ : Submodule (𝓞 D.host.E) (VS D).V) (m : (VS D).V ≃ₗ[D.host.E] (VS D).V),
      m ∈ NLam Λ (lf D (X.Fu u)) ↔ (F0 X u).InN (m : (VS D).V →ₗ[D.host.E] (VS D).V) ∧ m • Λ = Λ :=
    fun Λ m => mem_NLam_iff Λ _ (tu_ne D u) m
  have e4 : (t.lin⁻¹ * n * t.lin) • t.lam' = t.lam' ↔ n • t.lam = t.lam := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff, hlam]
  rw [GlobalTheory.DegCnt.NF.Gam, Subgroup.mem_inf, GlobalTheory.UnipStab.mem_R, MulAction.mem_stabilizer_iff, e1, e2, e3, hL, hL, e4]
  tauto
