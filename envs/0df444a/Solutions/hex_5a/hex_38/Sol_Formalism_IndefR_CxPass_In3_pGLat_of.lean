-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In3.pGLat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:16:41.793424+00:00
-- url     : https://prove2.me/submissions/3931caa9-ad1e-4b60-89e5-b098228c6786

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Definitions.hex_ec.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_RowGSurj
import Theorems.hex_fd.hex_28.Thm_Formalism_IndefR_CxPass_In3_mem_RRg
import Theorems.hex_3a.hex_76.Thm_Formalism_IndefR_CxPass_In3_hZ_of
import Theorems.hex_b5.hex_eb.Thm_Formalism_IndefR_CxPass_In3_key_g
import Theorems.hex_45.hex_28.Thm_Formalism_IndefR_CxPass_In3_inj_g
import Theorems.hex_26.hex_20.Thm_Formalism_DivisionValues_exponent_index_lattice_mem_matLat
import Theorems.hex_80.hex_db.Thm_Formalism_DivisionValues_exponent_index_lattice_mulVec_osmul
import Theorems.hex_8e.hex_eb.Thm_Formalism_IndefR_CxPass_In_hZ_of
import Theorems.hex_33.hex_fb.Thm_Formalism_IndefR_CxPass_In_inj_g
import Theorems.hex_bc.hex_49.Thm_Formalism_IndefR_CxPass_In_key_g
import Theorems.hex_f0.hex_ac.Thm_Formalism_IndefR_CxPass_In_mem_RRg
import Theorems.hex_bb.hex_a4.Thm_Formalism_IndefR_CxPass_Sand_act_toF
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_b1.hex_42.Thm_Formalism_L2_Indef_IndefLink2_toR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)
namespace Formalism.IndefR.CxPass.In3
theorem _root_.solution (_hJt : I.PJt) (hρ : I.PRho) : I.PGLat := by
  intro s hH g x hx
  rw [mem_RRg] at hx ⊢
  intro w
  obtain ⟨c, hc, z, hz, hzx⟩ := hx w
  obtain ⟨f, hf, rfl⟩ := (exponent_index_lattice.mem_matLat _ _ _).mp hz
  obtain ⟨f', hf', he⟩ := Sand.act_toF (B := I.A.fam.R (I.X.μ w)) (hv0 := hH.ok.ok2.conj) (hOk := hH.ok.ok2.what₂ _)
    (hX := hH.ok.ok2.irr) (Z := I.X.Z (I.X.μ w)) (hZ := hZ_of hH _) g f hf
  have hex : ∃ z ∈ (lv (faceOf3 I.A3 ⊥ 1 I.P1 I.ψ1 I.Dc I.Sp I.Zsc I.X.zs) false).abelian₂ (I.X.μ w),
      (I.A.fam.R (I.X.μ w)).r g (I.cg.toR I.X.zs false (I.X.μ w)
        ((lv (faceOf3 I.A3 ⊥ 1 I.P1 I.ψ1 I.Dc I.Sp I.Zsc I.X.zs) false).Pq (I.X.μ w) *ᵥ f)) =
        I.cg.toR I.X.zs false (I.X.μ w) z :=
    ⟨_, (exponent_index_lattice.mem_matLat _ _ _).mpr ⟨f', hf', rfl⟩, he⟩
  obtain ⟨z', hz', hze⟩ := hex
  refine ⟨c, hc, z', hz', ?_⟩
  rw [← exponent_index_lattice.mulVec_osmul, ← hzx]
  apply inj_g hH
  erw [key_g hH, (hρ s hH).2.2 g (I.X.rowMat I.cg false (I.X.μ w) *ᵥ ((lv (faceOf3 I.A3 ⊥ 1 I.P1 I.ψ1 I.Dc I.Sp I.Zsc I.X.zs) false).Pq (I.X.μ w) *ᵥ f)),
    key_g hH (I.X.μ w) ((lv (faceOf3 I.A3 ⊥ 1 I.P1 I.ψ1 I.Dc I.Sp I.Zsc I.X.zs) false).Pq (I.X.μ w) *ᵥ f), ← hze]
  exact hH.gequiv _ g _
end Formalism.IndefR.CxPass.In3
