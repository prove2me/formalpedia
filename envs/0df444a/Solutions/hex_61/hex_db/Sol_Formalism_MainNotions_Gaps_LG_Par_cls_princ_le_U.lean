-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.cls_princ_le_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:17:54.239151+00:00
-- url     : https://prove2.me/submissions/eb61d2de-87a2-421a-92cc-ccc61aeb6091

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Theorems.hex_8d.hex_02.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_princ_le_stabLb
import Theorems.hex_b6.hex_2a.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_princ_le_stabFun
import Theorems.hex_05.hex_b1.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_princ_le_iw
import Theorems.hex_71.hex_e6.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_princ_prV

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
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
open Formalism.MainNotions.Gaps.LG.Par
variable (P : Par F E k)
namespace Formalism.MainNotions.Gaps.LG.Par
theorem _root_.solution (hz : ∃ z : 𝓞 E, z * P.pz = (P.T : 𝓞 E))
    (hint : ∀ x ∈ P.Lb, x ∈ dualSet (P.σ : E →+* E) P.J P.Lb)
    (hdual : ∀ y ∈ dualSet (P.σ : E →+* E) P.J P.Lb, (P.T : E) • y ∈ P.Lb)
    (S : P.Splits) (g : GL (Fin k) 𝒜) (hU : g ∈ P.GA)
    (hg : g ∈ princ (n := Fin k) (𝒮).subtype (Ideal.span {((P.clsD : ℕ) : 𝒮)})) : g ∈ P.U S := by
  refine Subgroup.mem_inf.2 ⟨hU, ?_⟩
  rw [Subgroup.mem_iInf]
  intro v
  rw [Subgroup.mem_comap]
  have h1 : bc (prV (E := E) v) g ∈ UPts P.σ P.J (v.adicCompletion F) := afsplit_bc_mem P.σ P.J v g hU
  have h2 := cls_princ_prV (E := E) P.clsD v g hg
  have h3 : bc (prV (E := E) v) g ∈ levelVL P.σ P.J v P.Lb :=
    Subgroup.mem_inf.2 ⟨h1, P.cls_princ_le_stabLb hz v _ h2⟩
  unfold Par.Uloc
  split_ifs with hT h0 h1'
  · exact Subgroup.mem_inf.2 ⟨h3, P.cls_princ_le_stabFun hz hint hdual v _ h2⟩
  · exact Subgroup.mem_inf.2 ⟨h1, Subgroup.mem_comap.2 (P.cls_princ_le_iw 0 v h0 _ _ h2)⟩
  · exact Subgroup.mem_inf.2 ⟨h1, Subgroup.mem_comap.2 (P.cls_princ_le_iw 1 v h1' _ _ h2)⟩
  · exact h3
end Formalism.MainNotions.Gaps.LG.Par
