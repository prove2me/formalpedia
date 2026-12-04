-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.exists_redFG_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:01.605085+00:00
-- url     : https://prove2.me/submissions/c9eaf013-8743-42fa-b8af-678d0da710ef

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_2b.hex_eb.Thm_GlobalTheory_Mem_Col2_redGQ_eq_one
import Theorems.hex_6c.hex_0e.Thm_GlobalTheory_Mem_Col2_forgetFr_eq_iff
import Theorems.hex_2a.hex_d6.Thm_GlobalTheory_Mem_Col2_forgetFr_frm_smul
import Theorems.hex_1f.hex_e5.Thm_GlobalTheory_Mem_Col2_redFG_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (Λ : LevFam X.E X.K n SG) (Θ : LevFam X.E X.K n Q)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hd : Disjoint SG Q) (a : FormG (Λ.glue Θ).inv) (p q : DecoF X.E n ST SG Q)
    (h : a • forgetFr p = forgetFr q) : ∃ g : FrmG Λ (levRedFam Θ), redFG Λ Θ g = a ∧ g • p = q := by
  obtain ⟨g, rfl⟩ := redFG_surjective Λ Θ a
  rw [← forgetFr_frm_smul] at h
  obtain ⟨c, hc, e⟩ := (forgetFr_eq_iff hd _ _).1 h
  have hm : c ∈ (levRedFam Θ).grp := fun P _ => by
    show redGL n P.1 (c P) ∈ (Θ P).H
    rw [hc P]
    exact one_mem _
  let k : FrmG Λ (levRedFam Θ) := (1, 1, ⟨c, hm⟩)
  have hk : redFG Λ Θ k = 1 := Prod.ext rfl (Subtype.ext (redGQ_eq_one hc))
  exact ⟨k * g, by rw [map_mul, hk, one_mul], by rw [mul_smul, e]; rfl⟩
end GlobalTheory.Mem.Col2
