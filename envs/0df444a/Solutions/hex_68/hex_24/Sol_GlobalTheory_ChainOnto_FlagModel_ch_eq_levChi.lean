-- Prove2me | solution 1 for GlobalTheory.ChainOnto.FlagModel.ch_eq_levChi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:18:25.444035+00:00
-- url     : https://prove2.me/submissions/e66d9d55-c12d-4f46-a34a-39eab2141494

import Mathlib
import Definitions.hex_4f.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TowerIsChain
import Definitions.hex_89.hex_70.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevelLawOfPairLaw
import Theorems.hex_de.hex_d6.Thm_Formalism_IndefR_Lev_subgroupCharExtension_one_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.FlagModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {c : Com D} {s s' : PiLocalization₂ D}
namespace GlobalTheory.ChainOnto.FlagModel
theorem _root_.solution {j : ℕ} (hs : s.Is c j) (hP : c.P.H = ⊥) (κ : GA D s.V) :
    s.ch κ = Lev.levChi s.V s.β s.L κ := by
  obtain ⟨hr, ξ, hL⟩ := hs.lev
  have h1 : ext1 s.L.P.H s.L.P.chi (rTup s.β s.L (Lev.finE s.V κ)) = 1 := by
    have hb : s.L.P.H = ⊥ := by rw [hL]; exact hP
    unfold ext1
    split_ifs with hh
    · have : (⟨_, hh⟩ : s.L.P.H) = 1 := by
        apply Subtype.ext
        have := hh
        rw [hb] at this
        exact Subgroup.mem_bot.1 this
      rw [this, map_one]
    · rfl
  have h2 : ext1 (Lev.flagL s.L).P.H (Lev.flagL s.L).P.chi (rTup s.β (Lev.flagL s.L) (Lev.finE s.V κ)) = 1 :=
    Lev.subgroupCharExtension_one_apply _ _
  unfold PiLocalization₂.ch Lev.levChi levFn
  rw [h1, h2]
  rfl
end GlobalTheory.ChainOnto.FlagModel
