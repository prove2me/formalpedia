-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.isCompact_perpH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:27:12.366235+00:00
-- url     : https://prove2.me/submissions/5f69acfd-8b35-42dc-a373-83d6a08b87fd

import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Definitions.hex_8a.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_PsiVTrPairAddLeft
import Theorems.hex_8d.hex_c7.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isClosed_perpH
import Theorems.hex_99.hex_b0.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_perpH_subset
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2f.hex_83.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isCompact_ballH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {n : ℕ} {ψ : AddChar (AF F) ℂ}
  {v : HeightOneSpectrum (𝓞 F)} {μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E)} {νv : Measure (HermR (Fv F v) σ n)}
  {Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ}
variable {lam : Measure (Fin n → Fv F v ⊗[F] E)} {L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E)}
  {g : HermR (Fv F v) σ n → ℂ} {T : HermR (Fv F v) σ n}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
theorem _root_.solution (hψ : IsCharAF F ψ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hperp : ∀ R : ℝ, 0 < R → ∀ D : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), D ∈ HermR (Fv F v) σ n →
      (∀ b : HermR (Fv F v) σ n, nM v b.1 ≤ R → psiV F ψ v (trPair (Fv F v) b.1 D) = 1) → nM v D ≤ C₀ / R)
    (R : ℝ) (hR : 0 < R) : IsCompact (perpH σ ψ v (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n))) :=
  (isCompact_ballH v σ n (C₀ / R) (div_nonneg hC₀ hR.le)).of_isClosed_subset (isClosed_perpH hψ _)
    (perpH_subset hC₀ hperp R hR)
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
