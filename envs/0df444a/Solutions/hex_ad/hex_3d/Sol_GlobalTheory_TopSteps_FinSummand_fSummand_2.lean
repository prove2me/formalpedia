-- Prove2me | solution 2 for GlobalTheory.TopSteps.FinSummand.fSummand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:41.78218+00:00
-- url     : https://prove2.me/submissions/3df7a4aa-db13-4e21-8406-76788dab90c5

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsComplOfSaturated
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStableLatticeModIrreducibleEqBot
import Theorems.hex_41.hex_c0.Thm_GlobalTheory_TopSteps_FinSummand_summand_of_gal
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ae.hex_ec.Thm_GlobalTheory_BlochKatoIntegralScalars_compactSpace_GK
import Theorems.hex_e1.hex_df.Thm_GlobalTheory_Cyc_locLat_isOpen
import Theorems.hex_66.hex_05.Thm_GlobalTheory_H1fGeneratorBoundAlt_compactSpace_GK
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummand
open Module TensorProduct
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.PhiGam GlobalTheory.Models GlobalTheory.TopSteps
namespace GlobalTheory.TopSteps.FinSummand
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (S : TopSit P), Formalism.MainNotions.LocalSituation.bkADim (P.PD S.K) → Formalism.MainNotions.LocalSituation.fontCore (P.PD S.K) → S.CrysCalc → S.Vanish → S.FreeH → S.FSummand := by
  intro l _ P AI _ S hBK hF hC hV hH
  obtain ⟨⟨-, hA, hn, hemb, -, hlam⟩, ⟨-, hρ, hχ, -⟩, -⟩ := S.hyp
  have hO := (GlobalTheory.LocalIntegers.good_integers l S.LL).1
  haveI := GlobalTheory.BlochKatoIntegralScalars.compactSpace_GK S.K
  have h1 := (hC.2.1 S.Γ.T₀ S.D.U S.Γ.χ₁ S.D.w hρ hχ).2
  have h2 := (hC.2.1 S.Γ.T₀ S.D.U S.Γ.χ₁⁻¹ _ hρ h1).1
  have hK : Function.Bijective (algebraMap ↥(K0 S.K) ↥S.K.1) :=
    ⟨RingHom.injective _, fun x => ⟨⟨x.1, x.2, hA.1 x.2⟩, rfl⟩⟩
  exact summand_of_gal (P.PD S.K) hO hBK hF S.emb hemb hK hn S.D S.Γ (GlobalTheory.Cyc.locLat_isOpen hO S.Γ.T₀) h1.1 h2
    hlam hV.1 hH.1.2.1
end GlobalTheory.TopSteps.FinSummand
