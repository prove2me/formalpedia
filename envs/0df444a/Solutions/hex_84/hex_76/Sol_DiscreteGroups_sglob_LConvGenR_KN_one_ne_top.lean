-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenR.KN_one_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:06.116067+00:00
-- url     : https://prove2.me/submissions/fd33dc21-7b26-4bab-a566-74f621aaf62e

import Definitions.hex_73.hex_4f.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsColChar
import Definitions.hex_d2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipRadStdBlocksTwoNeBotStatement
import Definitions.hex_97.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvGen
import Theorems.hex_3b.hex_dc.Thm_DiscreteGroups_sglob_LConvGenR_step
import Theorems.hex_ad.hex_c5.Thm_DiscreteGroups_sglob_LConvGenR_KN_top
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix DiscreteGroups.sglob.LConvGenM DiscreteGroups.sglob.LConvGenF
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenR
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ (GL (Fin n) k) V) (ψ : AddChar k Circle)
namespace DiscreteGroups.sglob.LConvGenR
theorem _root_.solution [Nontrivial V] {c : kˣ} (hc : HasConductor ψ c) (hcusp : IsCuspidal π) :
    KN π ψ 1 ≠ ⊤ := by
  have hbase : ∀ m, n ≤ m → KN π ψ m ≠ ⊤ := fun m hm => by rw [KN_top π ψ m hm]; exact bot_ne_top
  have key : ∀ d, d + 1 ≤ n → KN π ψ (n - d) ≠ ⊤ := by
    intro d
    induction d with
    | zero => intro _; exact hbase _ (by omega)
    | succ d ih =>
      intro hd
      refine step π ψ hc hcusp (n - (d + 1)) (by omega) (by omega) ?_
      rw [show n - (d + 1) + 1 = n - d by omega]
      exact ih (by omega)
  by_cases hn : n ≤ 1
  · exact hbase 1 hn
  · have := key (n - 1) (by omega)
    rwa [show n - (n - 1) = 1 by omega] at this
end DiscreteGroups.sglob.LConvGenR
