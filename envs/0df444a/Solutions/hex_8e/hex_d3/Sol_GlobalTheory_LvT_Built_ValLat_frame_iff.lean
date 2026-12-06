-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.frame_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:48:24.784806+00:00
-- url     : https://prove2.me/submissions/d98b6c49-8c0b-4047-8e85-ad017e2b52e3

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_LvT_Built_ValLat_isBasisAt_iff
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec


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
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution (v : B.ch.A.vT) (s : Set (Fin (D.R.N i) → (M.Lc v).K)) (L : Submodule (𝓞 B.E) (Fin (D.R.N i) → B.E))
    (hs : ∀ x, (fun a => R.iK v (x a)) ∈ s ↔ x ∈ localization₂ (B.pr v).1.asIdeal L) (g : GL (Fin (D.R.N i)) B.E) :
    M.IsFrameS v (Matrix.GeneralLinearGroup.map (R.iK v).toRingHom g) s ↔ IsBasisAt (B.pr v).1 L g := by
  rw [isBasisAt_iff]
  have e : ∀ x : Fin (D.R.N i) → B.E,
      (Matrix.GeneralLinearGroup.map (R.iK v).toRingHom g).val *ᵥ (fun a => R.iK v (x a)) =
        fun a => R.iK v ((g.val *ᵥ x) a) := fun x =>
    funext fun a => (RingHom.map_mulVec (R.iK v).toRingHom g.val x a).symm
  have e2 : ∀ x : Fin (D.R.N i) → B.E, (fun a => R.iK v (x a)) ∈ (M.Lc v).std (D.R.N i) ↔
      ∀ a, (B.pr v).1.valuation B.E (x a) ≤ 1 := by
    intro x
    unfold LocF.std
    rw [Submodule.mem_pi]
    refine forall_congr' fun a => ?_
    rw [← R.iK_O, Submodule.mem_one]
    exact ⟨fun h => by obtain ⟨y, hy⟩ := h trivial; exact hy ▸ y.2, fun h _ => ⟨⟨_, h⟩, rfl⟩⟩
  unfold PtModel.IsFrameS
  constructor
  · intro h x
    rw [← hs, ← e, h, e2]
  · intro h y
    obtain ⟨x, rfl⟩ : ∃ x : Fin (D.R.N i) → B.E, y = fun a => R.iK v (x a) :=
      ⟨fun a => (R.iK v).symm (y a), funext fun a => ((R.iK v).apply_symm_apply _).symm⟩
    rw [e, hs, h, e2]
end GlobalTheory.LvT.Built.ValLat
