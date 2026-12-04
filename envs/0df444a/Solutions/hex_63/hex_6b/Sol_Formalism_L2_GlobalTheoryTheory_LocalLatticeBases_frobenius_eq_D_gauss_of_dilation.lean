-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.frobenius_eq_D_gauss_of_dilation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:01:55.649008+00:00
-- url     : https://prove2.me/submissions/d627b507-1c09-44a0-9cf1-4da0a8206024

import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_7a.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesForms
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Theorems.hex_cf.hex_a3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_character_sum_nonzero_duals
import Theorems.hex_4a.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_down_transport_diamond
import Theorems.hex_73.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobenius_eq_dual_sum
import Theorems.hex_05.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobenius_diamond_character_sum
import Theorems.hex_ea.hex_e2.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_sum_diamond_eq_norm
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 2000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (hL : DnDilLoc Tf) :
    ∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ Formalism.MainNotions.product_first_zeroth_parts.MramI D u i,
      Formalism.MainNotions.product_first_zeroth_parts.FFop D u i v φ = Formalism.MainNotions.product_first_zeroth_parts.Dop D u i v (Formalism.MainNotions.product_first_zeroth_parts.Gs D u i v φ) := by
  intro i hi v φ hφ
  have hφF : φ ∈ (D.fm u).Fi i := (Submodule.mem_inf.1 hφ).1
  have hN : Formalism.MainNotions.product_first_zeroth_parts.Nm D u i v φ = 0 := by
    have h2 := (Submodule.mem_inf.1 hφ).2
    rw [Submodule.mem_iInf] at h2
    exact LinearMap.mem_ker.1 (h2 v)
  funext c
  rw [frobenius_eq_dual_sum, frobenius_diamond_character_sum]
  have hk : ∀ g ∈ Finset.univ.filter
      (fun g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c) => g ((D.fm u).te i v c) = 1),
      ∑ a : ((D.mem u).A.Fv v)ˣ, (D.mem u).A.psiT v (a : (D.mem u).A.Fv v) •
        (D.fm u).dnT i v c g (Formalism.MainNotions.product_first_zeroth_parts.dia D u i v a φ ((D.fm u).dn i v c g)) =
      ∑ a : ((D.mem u).A.Fv v)ˣ, (D.mem u).A.psiT v (a : (D.mem u).A.Fv v) •
        (D.fm u).dnT i v c ((a : (D.mem u).A.Fv v) • g) (φ ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g))) := by
    intro g hg
    have hg0 : g ≠ 0 := by
      intro h0; have := (Finset.mem_filter.1 hg).2; rw [h0, LinearMap.zero_apply] at this; exact zero_ne_one this
    exact Finset.sum_congr rfl (fun a _ => by rw [down_transport_diamond Tf hL i hi v c g hg0 a φ hφF])
  rw [Finset.sum_congr rfl hk]
  have hZ : ∀ g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c), g ≠ 0 →
      ∑ a : ((D.mem u).A.Fv v)ˣ,
        (D.fm u).dnT i v c ((a : (D.mem u).A.Fv v) • g) (φ ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g))) = 0 := by
    intro g hg
    have e : ∀ a : ((D.mem u).A.Fv v)ˣ,
        (D.fm u).dnT i v c ((a : (D.mem u).A.Fv v) • g) (φ ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g))) =
          (D.fm u).dnT i v c g (Formalism.MainNotions.product_first_zeroth_parts.dia D u i v a φ ((D.fm u).dn i v c g)) :=
      fun a => (down_transport_diamond Tf hL i hi v c g hg a φ hφF).symm
    rw [Finset.sum_congr rfl (fun a _ => e a), ← map_sum, sum_diamond_eq_norm, hN]
    exact map_zero _
  convert character_sum_nonzero_duals ((D.mem u).A.psiT v) ((D.fm u).te i v c)
    (fun g => (D.fm u).dnT i v c g (φ ((D.fm u).dn i v c g))) hZ
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
