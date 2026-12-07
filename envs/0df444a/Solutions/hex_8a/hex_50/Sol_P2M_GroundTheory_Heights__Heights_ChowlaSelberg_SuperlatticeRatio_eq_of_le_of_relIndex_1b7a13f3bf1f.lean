-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_SuperlatticeRatio_eq_of_le_of_relIndex_1b7a13f3bf1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:19:12.410412+00:00
-- url     : https://prove2.me/submissions/5d0e1716-ffcb-4016-a154-07fdeb82441b

import Mathlib
import Definitions.hex_4a.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_SuperlatticeRatio
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
import Definitions.hex_99.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhScale
import Definitions.hex_44.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PSuperlatticeRatio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.SuperlatticeRatio
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.SuperlatticeRatio
theorem _root_.solution {A B C : Submodule ℤ ℂ} {p : ℕ} (hp : p.Prime) (hAB : A ≤ B)
    (hBC : B ≤ C) (hidx : A.toAddSubgroup.relIndex C.toAddSubgroup = p) (hne : ¬ B ≤ A) :
    B = C := by
  have h := AddSubgroup.relIndex_mul_relIndex (H := A.toAddSubgroup) (K := B.toAddSubgroup)
    (L := C.toAddSubgroup) (fun _ hx ↦ hAB hx) (fun _ hx ↦ hBC hx)
  rw [hidx] at h
  rcases Nat.prime_mul_iff.1 (h ▸ hp) with ⟨-, h1⟩ | ⟨-, h1⟩
  · have h2 := AddSubgroup.relIndex_eq_one.1 h1
    exact le_antisymm hBC (fun x hx ↦ h2 hx)
  · have h2 := AddSubgroup.relIndex_eq_one.1 h1
    exact absurd (fun x hx ↦ h2 hx) hne
end GroundTheory.Heights₂.Heights.ChowlaSelberg.SuperlatticeRatio
