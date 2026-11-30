-- Prove2me | solution 1 for P2M_ReciprocityTheory_PGsh_DualPair___comp__L_ad60e1a2b4a5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-26T21:59:56.963458+00:00
-- url     : https://prove2.me/submissions/d09db798-d355-46c9-8f15-f1a2c4ab279d

import Definitions.hex_b5.hex_b3.Def_ReciprocityTheory_DualLattices_ModuliPointsState
import Definitions.hex_1c.hex_ec.Def_ReciprocityTheory_DualLattices_IsFibreSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
open ReciprocityTheory.PGsh.DualPair
variable {R : LAlg R₀} (Dp : DualPair R)
theorem _root_.solution (c : (R : Type u)) : Dp.π.comp (Dp.μL c) = Dp.π := by
  refine Subtype.ext (AlgHom.ext fun d => ?_)
  first
  | exact Dp.sect d
  | rfl
  | (show Dp.fμ 0 d = Dp.σ.1 (Dp.π.1 d); simp [ReciprocityTheory.PGsh.DualPair.fμ])
  | (show Dp.fμ c (Dp.σ.1 d) = Dp.σ.1 d; simp [ReciprocityTheory.PGsh.DualPair.fμ, Dp.sect])
  | (show Dp.π.1 (Dp.fμ c d) = Dp.π.1 d; simp [ReciprocityTheory.PGsh.DualPair.fμ, Dp.sect])
  | (apply Subtype.ext; show (Dp.σ.1 (Dp.π.1 (Dp.σ.1 (Dp.π.1 d))) , _) = _; simp [Dp.sect])
  | (apply Subtype.ext; refine Prod.ext ?_ ?_ <;> simp [ReciprocityTheory.PGsh.DualPair.i₁L, ReciprocityTheory.PGsh.DualPair.i₂L, ReciprocityTheory.PGsh.mkLHom, ReciprocityTheory.PGsh.LHom.comp, Dp.sect] <;> simp [Dp.sect])
  | (simp [ReciprocityTheory.PGsh.DualPair.sL, ReciprocityTheory.PGsh.DualPair.i₁L, ReciprocityTheory.PGsh.DualPair.i₂L, ReciprocityTheory.PGsh.DualPair.sA, ReciprocityTheory.PGsh.mkLHom, ReciprocityTheory.PGsh.LHom.comp, ReciprocityTheory.PGsh.LHom.id, Dp.sect])
  | (show Dp.sA ⟨(d, Dp.σ.1 (Dp.π.1 d)), (Dp.sect (Dp.π.1 d)).symm⟩ = d; simp [ReciprocityTheory.PGsh.DualPair.sA, ReciprocityTheory.PGsh.DualPair.sf, Dp.sect])
  | (show Dp.sA ⟨(Dp.σ.1 (Dp.π.1 d), d), Dp.sect (Dp.π.1 d)⟩ = d; simp [ReciprocityTheory.PGsh.DualPair.sA, ReciprocityTheory.PGsh.DualPair.sf, Dp.sect])



