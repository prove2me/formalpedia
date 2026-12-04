-- Prove2me | solution 1 for PositivityTheory.Exh.tripleProductMap_injective_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:19:48.920163+00:00
-- url     : https://prove2.me/submissions/f98fe594-7211-409d-bdbf-02b1a0dd0c2d

import Mathlib
import Definitions.hex_ff.hex_32.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidDefs
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_a2.hex_b2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidExact
import Theorems.hex_8a.hex_fa.Thm_PositivityTheory_Exh_extL_exact
import Theorems.hex_5e.hex_5f.Thm_PositivityTheory_Exh_extR_exact
import Theorems.hex_27.hex_35.Thm_P2M_PositivityTheory_Exh_ind_Map_exact_7d679b2b0e96
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {nA nB m m' N : ℕ} {VA VB V₁ V₂ V₃ : Type} [AddCommGroup VA] [Module ℂ VA] [AddCommGroup VB] [Module ℂ VB]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
set_option maxHeartbeats 1000000
namespace RiemannTripleProof
abbrev InjectivePart (h2 : m + nB = m') (h1 : nA + m' = N) (PA : Representation ℂ (GL (Fin nA) k) VA)
    (PB : Representation ℂ (GL (Fin nB) k) VB) {τ₁ : Representation ℂ (GL (Fin m) k) V₁}
    {τ₂ : Representation ℂ (GL (Fin m) k) V₂} {τ₃ : Representation ℂ (GL (Fin m) k) V₃}
    (f : τ₁.IntertwiningMap τ₂) (g : τ₂.IntertwiningMap τ₃) : Prop :=
  Function.Injective (tripleProductMap h2 h1 PA PB f)
abbrev ExactPart (h2 : m + nB = m') (h1 : nA + m' = N) (PA : Representation ℂ (GL (Fin nA) k) VA)
    (PB : Representation ℂ (GL (Fin nB) k) VB) {τ₁ : Representation ℂ (GL (Fin m) k) V₁}
    {τ₂ : Representation ℂ (GL (Fin m) k) V₂} {τ₃ : Representation ℂ (GL (Fin m) k) V₃}
    (f : τ₁.IntertwiningMap τ₂) (g : τ₂.IntertwiningMap τ₃) : Prop :=
  Function.Exact (tripleProductMap h2 h1 PA PB f) (tripleProductMap h2 h1 PA PB g)
end RiemannTripleProof
namespace PositivityTheory.Exh
theorem _root_.solution (h2 : m + nB = m') (h1 : nA + m' = N) (PA : Representation ℂ (GL (Fin nA) k) VA)
    (PB : Representation ℂ (GL (Fin nB) k) VB) {τ₁ : Representation ℂ (GL (Fin m) k) V₁}
    {τ₂ : Representation ℂ (GL (Fin m) k) V₂} {τ₃ : Representation ℂ (GL (Fin m) k) V₃}
    (f : τ₁.IntertwiningMap τ₂) (g : τ₂.IntertwiningMap τ₃) (hf : Function.Injective f)
    (hfg : Function.Exact f g) :
    RiemannTripleProof.InjectivePart h2 h1 PA PB f g ∧ RiemannTripleProof.ExactPart h2 h1 PA PB f g := by
  have s1 := extL_exact (G := GL (Fin m) k) (H := GL (Fin nB) k) f g PB hf hfg
  have s2 := ind₂Map_exact (k := k) (stdSum h2) (extL f PB) (extL g PB) s1.1 s1.2
  have s3 := extR_exact (G := GL (Fin m') k) (H := GL (Fin nA) k) PA (ind₂Map (k := k) (stdSum h2) (extL f PB))
    (ind₂Map (k := k) (stdSum h2) (extL g PB)) s2.1 s2.2
  exact ind₂Map_exact (k := k) (stdSum h1) (extR PA (ind₂Map (k := k) (stdSum h2) (extL f PB)))
    (extR PA (ind₂Map (k := k) (stdSum h2) (extL g PB))) s3.1 s3.2
end PositivityTheory.Exh
