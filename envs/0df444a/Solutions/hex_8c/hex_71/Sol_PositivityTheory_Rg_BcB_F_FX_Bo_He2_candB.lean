-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FX.Bo.He2.candB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:34:52.797811+00:00
-- url     : https://prove2.me/submissions/42c132c6-38d3-4b23-bfb9-a1f59d1a003a

import Definitions.hex_f6.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictJoin
import Definitions.hex_fe.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_FinReps
import Theorems.hex_88.hex_d0.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_He2_fin_reps
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo PositivityTheory.Rg.BcB.F.FX.Bo.He2
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.CG
set_option maxHeartbeats 4000000
namespace PositivityTheory.Rg.BcB.F.FX.Bo.He2
theorem _root_.solution (hEq : StrictEqv) (hSPr : StrictProd) (hSJ : StrictJoin) (hII : IsoInv) (hAd : AdmProd)
    {hR : Rd.ReadLimit} {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : Submodule ℂ (UA E n → ℂ)}
    {S : Finset (Pl E)} (F₀ : Frame0 hR π S) (d : LocData E n) (kA kB : F₀.C.ι → ℕ)
    (PA : ∀ i, Fin (kA i) → Pre E (F₀.C.a i)) (PB : ∀ i, Fin (kB i) → Pre E (n - F₀.C.a i))
    (hcls : ∀ i s₁ s₂ Pa Pb D, F₀.Cand d i s₁ s₂ Pa Pb D → (∃ ja, Strict Pa (PA i ja)) ∧ ∃ jb, Strict Pb (PB i jb)) :
    ClauseB F₀ d := by
  intro w hw
  obtain ⟨k, Dl, hD⟩ := fin_reps (X := Σ i : F₀.C.ι, Fin (kA i) × Fin (kB i)) (α := Pre E n) fun x D =>
    ∃ Pa Pb, IsJoin (F₀.μ ^ (n - F₀.C.a x.1)) (F₀.μ ^ F₀.C.a x.1) Pa Pb D ∧ Strict Pa (PA x.1 x.2.1) ∧ Strict Pb (PB x.1 x.2.2)
  refine ⟨k, Dl, fun i s₁ s₂ Pa Pb D hc => ?_⟩
  obtain ⟨⟨ja, ha⟩, ⟨jb, hb⟩⟩ := hcls i s₁ s₂ Pa Pb D hc
  obtain ⟨j, Pa', Pb', hj, ha', hb'⟩ := hD ⟨i, ja, jb⟩ D ⟨Pa, Pb, hc.ctx.join, ha, hb⟩
  have hs : Strict D (Dl j) := hSJ E n _ _ _ _ Pa Pa' Pb Pb' D _ hc.ctx.join hj
    ((hEq E _ Pa _ Pa').2 ha ((hEq E _ Pa' _ Pa').1 ha')) ((hEq E _ Pb _ Pb').2 hb ((hEq E _ Pb' _ Pb').1 hb'))
  have hI := hII _ _ _ (prodAt D w) (prodAt (Dl j) w) (hSPr E n D (Dl j) hs w) (F₀.d₀.K' w)
  exact ⟨j, fun τ => hI.1 τ.V τ.ρ, hI.2.1, hAd E n (Dl j) w _ (F₀.ok₀.K' w hw).1 (F₀.ok₀.K' w hw).2.1⟩
end PositivityTheory.Rg.BcB.F.FX.Bo.He2
