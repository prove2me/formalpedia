-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.cls_princ_le_stabFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:54:55.15051+00:00
-- url     : https://prove2.me/submissions/c71fed83-11ee-44c8-b6a9-670920704d37

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Theorems.hex_31.hex_eb.Thm_Formalism_MainNotions_Gaps_LG_cls_princ_move
import Theorems.hex_c8.hex_67.Thm_Formalism_MainNotions_Gaps_LG_cls_princ_stab
import Theorems.hex_2b.hex_88.Thm_Formalism_MainNotions_Gaps_LG_cls_latS_entries
import Theorems.hex_df.hex_fe.Thm_Formalism_MainNotions_Gaps_LG_cls_latS_contains
import Theorems.hex_b0.hex_8d.Thm_Formalism_MainNotions_Gaps_LG_cls_latS_mono
import Theorems.hex_54.hex_5f.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_T_single
import Theorems.hex_6f.hex_c8.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_Ld_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.UG.P
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
open Formalism.MainNotions.Gaps.LG.Par
variable (P : Par F E k)
variable (hz : ∃ z : 𝓞 E, z * P.pz = (P.T : 𝓞 E))
  (hint : ∀ x ∈ P.Lb, x ∈ dualSet (P.σ : E →+* E) P.J P.Lb)
  (hdual : ∀ y ∈ dualSet (P.σ : E →+* E) P.J P.Lb, (P.T : E) • y ∈ P.Lb)
include hz hint hdual
namespace Formalism.MainNotions.Gaps.LG.Par
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin k) (E ⊗[F] v.adicCompletion F))
    (hg : g ∈ princ (n := Fin k) (intV E v).subtype (Ideal.span {((P.clsD : ℕ) : intV E v)})) :
    g ∈ stabFun (P.LdV v) (P.fT v) := by
  have hI : Ideal.span {((P.clsD : ℕ) : intV E v)} ≤
      Ideal.span {((P.T : ℕ) : intV E v) * ((P.T : ℕ) : intV E v)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨((P.gp 0 * P.gp 1 : ℕ) : intV E v), by unfold Par.clsD; push_cast; ring⟩
  have hle : P.Lb ≤ P.Ld := fun x hx => Submodule.subset_span (hint x hx)
  have hst : g ∈ stabGL (P.LdV v) :=
    cls_princ_stab (intV E v) _ ((P.T : ℕ) : intV E v) ((P.T : ℕ) : intV E v) hI (P.LdV v)
      (cls_latS_entries v P.Ld P.T (P.cls_Ld_entries hdual))
      (fun y hy => cls_latS_mono v hle (cls_latS_contains v P.Lb P.T (P.cls_T_single hz) y hy)) g hg
  refine ⟨hst, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := cls_princ_move (intV E v) _ ((P.T : ℕ) : intV E v) ((P.T : ℕ) : intV E v) hI (P.LdV v)
      (cls_latS_entries v P.Ld P.T (P.cls_Ld_entries hdual)) g hg x.1 x.2
  unfold Par.fT
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine Submodule.mem_sup_left ?_
  rw [Submodule.mem_comap]
  show (g : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) *ᵥ x.1 - x.1 ∈ P.LbV v
  rw [hxy, add_sub_cancel_left]
  exact cls_latS_contains v P.Lb P.T (P.cls_T_single hz) y hy
end Formalism.MainNotions.Gaps.LG.Par
