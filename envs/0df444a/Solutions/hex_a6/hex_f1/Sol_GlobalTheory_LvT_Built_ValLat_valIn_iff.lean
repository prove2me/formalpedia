-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.valIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:39.358788+00:00
-- url     : https://prove2.me/submissions/5f6ca7af-1b68-4262-b887-9134ae6eacf9

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_5f.hex_e1.Thm_Formalism_L2_Col_evV_mem_ValC
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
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
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
include R
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution (w : D.what₂.places.Pl) (L : (B.I.S i).Cl → Submodule (𝓞 B.E) (Fin (D.R.N i) → B.E))
    (W : M.Pt → Set M.Val) (hW : ∀ c y, y ∈ W (R.pt c.1 ((B.I.S i).rep c)) ↔ y ∈ wl M w (L c)) (φ : Fn B.ch i) :
    (∀ c, ∃ F ∈ B.valAt w i (L c), φ c = B.ev i F) ↔ M.ValIn W φ := by
  refine forall_congr' fun c => ?_
  replace hW : ∀ y, y ∈ W (M.rep c) ↔ y ∈ wl M w (L c) := fun y => (R.rep_eq c).symm ▸ hW c y
  constructor
  · rintro ⟨F, hF, e⟩
    have hm : B.ev i F ∈ M.Val := by
      rw [R.val_eq]
      exact evV_mem_ValC B.emb 1 _ D.what₂.embLL F
    exact ⟨⟨_, hm⟩, (hW _).2 ⟨F, hF, rfl⟩, e⟩
  · rintro ⟨y, hy, e⟩
    obtain ⟨F, hF, e'⟩ := (hW y).1 hy
    exact ⟨F, hF, e.trans e'⟩
end GlobalTheory.LvT.Built.ValLat
