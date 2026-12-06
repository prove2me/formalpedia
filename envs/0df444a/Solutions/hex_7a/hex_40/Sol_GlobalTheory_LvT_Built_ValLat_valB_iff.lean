-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.valB_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:57:58.990515+00:00
-- url     : https://prove2.me/submissions/7532d583-201f-424d-88a1-975f743df3e5

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_30.hex_af.Thm_Formalism_GradedWeylDivisibility_blockActTensor
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_ff.hex_95.Thm_Formalism_L2_DIV_basisAtEx
import Theorems.hex_b2.hex_bd.Thm_Formalism_MainNotions_product_first_zeroth_parts_natW_wSh
import Theorems.hex_49.hex_e1.Thm_GlobalTheory_LvT_Built_ValLat_co_eq_iff
import Theorems.hex_63.hex_46.Thm_GlobalTheory_LvT_Built_ValLat_exists_map
import Theorems.hex_c8.hex_48.Thm_GlobalTheory_LvT_Built_ValLat_gm_basis
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_LvT_Built_ValLat_isBasisAt_iff
import Theorems.hex_5a.hex_36.Thm_GlobalTheory_LvT_Built_ValLat_map_actP
import Theorems.hex_8b.hex_c2.Thm_GlobalTheory_LvT_Built_ValLat_mem_VV_of_locP
import Theorems.hex_67.hex_7b.Thm_GlobalTheory_LvT_Built_ValLat_mem_intSpan_iff
import Theorems.hex_a5.hex_26.Thm_GlobalTheory_LvT_Built_ValLat_mem_localization_delAtr
import Theorems.hex_17.hex_4f.Thm_GlobalTheory_LvT_Built_ValLat_mov_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Fin
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Fin
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Space
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
end Space
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem frame_iff (v : B.ch.A.vT) (s : Set (Fin (D.R.N i) → (M.Lc v).K)) (L : Submodule (𝓞 B.E) (Fin (D.R.N i) → B.E))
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
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
variable (B i)
end GlobalTheory.LvT.Built.ValLat
end
end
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
theorem solution (hS : B.Sees) {w : D.what₂.places.Pl} (hw : OverT B.ch w) (V : Finset B.ch.A.vT) (p : M.Pt)
    {L : Submodule (𝓞 B.E) (Fin (D.R.N i) → B.E)} (hL : Submodule.IsLattice B.E L)
    (hs : ∀ v x, (fun a => R.iK v (x a)) ∈ (open Classical in
      if B.ch.fm.seenP w = true ∧ v ∉ V then ((p.2 v).1.L : Set _) else (p.2 v).ker) ↔ x ∈ localization₂ (B.pr v).1.asIdeal L)
    (y : M.Val) :
    y ∈ (coord R hS).valB w V p ↔ y ∈ wl M w (if B.Z.seenP w then L else dual (hStd B.E _) L) := by
  have hL' : Submodule.IsLattice B.E (if B.Z.seenP w then L else dual (hStd B.E _) L) := by
    split_ifs
    · exact hL
    · exact dual_lattice hL
  have key : ∀ g : B.ch.A.vT → GL (Fin (D.R.N i)) B.E, (∀ v, IsBasisAt (B.pr v).1 L (g v)) → ∀ F : B.V i,
      F ∈ B.valAt w i (if B.Z.seenP w then L else dual (hStd B.E _) L) ↔
      ∃ z ∈ localization₂ (D.plEq w).asIdeal (delStd D.what₂.LL (B.lam i)), F.1 = actP (B.lam i) (fun τ =>
        gm R w ((B.ch.fm.tauOf w).symm τ)
          (Matrix.GeneralLinearGroup.map (R.iK _).toRingHom (g ((B.ch.fm.tauOf w).symm τ)))) z := by
    intro g hg F
    refine mem_localization_delAtr B.emb (B.lam i) (D.plEq w) hL' _ (fun τ => ?_) F
    have := gm_basis R hS hw hL ((B.ch.fm.tauOf w).symm τ) (hg _)
    rwa [Equiv.apply_symm_apply] at this
  constructor
  · rintro ⟨h, hh, z, hz, e⟩
    choose g hg using fun v => exists_map R v (h v)
    obtain rfl : h = _ := funext hg
    obtain ⟨z₀, hz₀, rfl⟩ := (mem_intSpan_iff D w _ _ (natW_lam B i) z).1 hz
    rw [mov_eq, ← map_actP] at e
    let F : B.V i := ⟨_, polyAction_mem_VV (B.lam i) (fun τ =>
        gm R w ((B.ch.fm.tauOf w).symm τ)
          (Matrix.GeneralLinearGroup.map (R.iK _).toRingHom (g ((B.ch.fm.tauOf w).symm τ))))
        (mem_VV_of_locP _ _ hz₀)⟩
    exact ⟨F, (key g (fun v => (frame_iff R v _ L (hs v) _).1 (hh v)) F).2 ⟨z₀, hz₀, rfl⟩, (co_eq_iff R y F).1 e⟩
  · rintro ⟨F, hF, e⟩
    choose g hg using fun v : B.ch.A.vT => basisAtEx B.E _ L hL (B.pr v).1
    obtain ⟨z₀, hz₀, hFz⟩ := (key g hg F).1 hF
    refine ⟨fun v => Matrix.GeneralLinearGroup.map (R.iK v).toRingHom (g v),
      fun v => (frame_iff R v _ L (hs v) _).2 (hg v), _, (mem_intSpan_iff D w _ _ (natW_lam B i) _).2 ⟨z₀, hz₀, rfl⟩, ?_⟩
    rw [mov_eq, ← map_actP, ← hFz]
    exact (co_eq_iff R y F).2 e
