-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.isCompact_ballH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:52:37.729208+00:00
-- url     : https://prove2.me/submissions/dd85b92c-9796-4dfb-87a1-390313edc5d4

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_6a.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ContinuousLatticeNorm
import Theorems.hex_e4.hex_df.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isClosed_herm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_39.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isCompact_ballM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {n : ℕ} {ψ : AddChar (AF F) ℂ}
  {v : HeightOneSpectrum (𝓞 F)} {μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E)} {νv : Measure (HermR (Fv F v) σ n)}
  {lam : Measure (Fin n → Fv F v ⊗[F] E)} {L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E)}
  {Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ} {g : HermR (Fv F v) σ n → ℂ} {T : HermR (Fv F v) σ n}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
theorem _root_.solution (R : ℝ) : IsCompact {b : HermR (Fv F v) σ n | nM v b.1 ≤ R} :=
  (isClosed_herm (v := v) σ n).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_ballM (v := v) (p := n) (q := n) R)
end PositivityTheory.SiegelWeilFormula.SwLocFin
