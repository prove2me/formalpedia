-- Prove2me | solution 1 for Formalism.IndefR.FWT.mem_MK_formsN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:23:43.534392+00:00
-- url     : https://prove2.me/submissions/991d95f8-c7b9-484e-9d8b-df68dc9f8927

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_fd.hex_94.Thm_Formalism_IndefR_FWT_FWTie_mem_MK
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_83.hex_9d.Thm_Formalism_IndefR_Arith_FormsL_mem_MK
import Theorems.hex_2a.hex_7c.Thm_Formalism_L2_Pj_Core_nrmM_le_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (n : Fin D.R.m → ℕ)
namespace Formalism.IndefR.FWT
theorem _root_.solution {i : Fin D.R.m} {m : ℕ} (hb : HasB T.Q.c.F (Cu T κ i) m) (x : Fin m → D.what₂.LL) :
    x ∈ (formsN T R κ v₀ i m).MK ↔ ∃ f, IntAll T κ f ∧ crdOr T.Q.c.F D.what₂.LL (Cu T κ i) m f = x := by
  have key : ∀ f la y, (formsN T R κ v₀ i m).nrm la y ⟨crdOr T.Q.c.F D.what₂.LL (Cu T κ i) m f, f, rfl⟩ ≤ 1 ↔
      0 ≤ y.1 (f : T.R ((i : ℕ) + 1)) := fun f la y =>
    (congrArg (fun g : Cu T κ i => T.nrmM ((i : ℕ) + 1) la y (g : T.R ((i : ℕ) + 1)) ≤ 1) (secOr_apply hb f)).to_iff.trans
      (T.nrmM_le_one_iff _ la y _)
  rw [FormsL.mem_MK]
  constructor
  · rintro ⟨⟨f, rfl⟩, h⟩
    exact ⟨f, fun la y => (key f la y).1 (h la y), rfl⟩
  · rintro ⟨f, h, rfl⟩
    exact ⟨⟨f, rfl⟩, fun la y => (key f la y).2 (h la y)⟩
end Formalism.IndefR.FWT
