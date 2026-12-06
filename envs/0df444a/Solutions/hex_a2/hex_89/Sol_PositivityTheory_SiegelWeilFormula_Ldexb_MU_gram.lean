-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ldexb.MU_gram
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:19:06.679297+00:00
-- url     : https://prove2.me/submissions/45220fc8-f3fb-43b9-be06-b64a868b51f8

import Definitions.hex_26.hex_bf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_GramInvSmul
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_da.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_IncMInvmul
import Theorems.hex_17.hex_0e.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_dg_jeps
import Theorems.hex_d7.hex_67.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_gram_A
import Theorems.hex_98.hex_88.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_incGL_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.Ldexb
set_option linter.unusedSectionVars false
section Generic
variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] [DecidableEq ι] (c : S →ₐ[R] S)
end Generic
end PositivityTheory.SiegelWeilFormula.Ldexb
end
end
section
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.Ldexb
set_option linter.unusedSectionVars false
section Generic
variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] [DecidableEq ι] (c : S →ₐ[R] S)
end Generic
end PositivityTheory.SiegelWeilFormula.Ldexb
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
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
theorem solution {Y Y₀ : Spc F E n} {b b₀ : GL (Fin n ⊕ Fin n) E} {ε ε₀ : ℤˣ}
    (he : b.1ᵀ * dbl Y.J * b.1.map σ = Ald.jeps n ε) (he₀ : b₀.1ᵀ * dbl Y₀.J * b₀.1.map σ = Ald.jeps n ε₀)
    (r : (AE F E)ˣ) (hr : ((ε : ℤ) : AE F E) * cA σ (r : AE F E) = ((ε₀ : ℤ) : AE F E) * (r : AE F E)) :
    (MU b b₀ r).1ᵀ * dbl (incM F Y.J) * (MU b b₀ r).1.map (cA σ) = (r : AE F E) • dbl (incM F Y₀.J) := by
  have h1 := gram_A (F := F) he
  have h0 := gram_inv (cA σ) (incGL (F := F) b₀) (gram_A (F := F) he₀)
  rw [incGL_inv] at h0
  simp only [MU, Units.val_mul, Matrix.transpose_mul, map_mul_c]
  calc (incGL b₀⁻¹).1ᵀ * ((dgU r).1ᵀ * (incGL b).1ᵀ) * dbl (incM F Y.J) *
        ((incGL b).1.map (cA σ) * (dgU r).1.map (cA σ) * (incGL b₀⁻¹).1.map (cA σ)) =
      (incGL b₀⁻¹).1ᵀ * ((dgU r).1ᵀ * ((incGL b).1ᵀ * dbl (incM F Y.J) * (incGL b).1.map (cA σ)) * (dgU r).1.map (cA σ)) *
        (incGL b₀⁻¹).1.map (cA σ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, dg_jeps r ε ε₀ hr, Matrix.mul_smul, Matrix.smul_mul, h0]
