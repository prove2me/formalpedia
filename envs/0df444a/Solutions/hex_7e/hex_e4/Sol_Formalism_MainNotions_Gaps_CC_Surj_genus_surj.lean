-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.genus_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:00:16.91671+00:00
-- url     : https://prove2.me/submissions/f2ca69f4-9f54-42fd-8cf4-2c93cf1de52d

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_d8.hex_fb.Thm_Formalism_MainNotions_Gaps_CC_Surj_glue_globLat
import Theorems.hex_09.hex_3e.Thm_Formalism_MainNotions_Gaps_CC_Surj_indA_complete
import Theorems.hex_6e.hex_75.Thm_Formalism_MainNotions_Gaps_CC_Surj_indA_div
import Theorems.hex_a0.hex_59.Thm_Formalism_MainNotions_Gaps_CC_Surj_algebraMap_coe_mul
import Theorems.hex_b3.hex_a0.Thm_Formalism_MainNotions_Gaps_CC_Surj_smul_int_mem
import Theorems.hex_ab.hex_b3.Thm_Formalism_MainNotions_Gaps_CC_Surj_exists_denom
import Theorems.hex_29.hex_d0.Thm_Formalism_MainNotions_Gaps_CC_Surj_finite_places_of_mem
import Theorems.hex_2d.hex_ae.Thm_Formalism_MainNotions_Gaps_CC_Surj_genus_local
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution (σ : E →ₐ[F] E) (hσ : (σ : E →+* E) = starRingEnd E)
    (hfix : ∀ e, σ e = e → ∃ a : F, algebraMap F E a = e)
    (h : (n → E) →ₗ⋆[E] (n → E) →ₗ[E] E) (L M : Submodule (𝓞 E) (n → E))
    (hLfin : Module.Finite (𝓞 E) L) (hLspan : Submodule.span E (L : Set (n → E)) = ⊤)
    (hM : M ∈ Formalism.HermitianLatticesTheory.genus h L) :
    ∃ g ∈ UPts σ (gram h) 𝔸, globLat g L = M := by
  classical
  obtain ⟨hMlat, hgen⟩ := hM
  have hMfg : M.FG := hMlat.fg
  have hMspan : Submodule.span E (M : Set (n → E)) = ⊤ := hMlat.span_eq_top
  obtain ⟨D1, hD1, h1⟩ := exists_denom (F := F) L M hLspan hMfg
  obtain ⟨D2, hD2, h2⟩ := exists_denom (F := F) M L hMspan (Module.Finite.iff_fg.1 hLfin)
  have hD : D1 * D2 ≠ 0 := mul_ne_zero hD1 hD2
  set S : Finset (HeightOneSpectrum (𝓞 F)) := (finite_places_of_mem (D1 * D2) hD).toFinset with hS
  have hSmem : ∀ w, w ∉ S → D1 * D2 ∉ w.asIdeal := by
    intro w hw hmem
    exact hw ((Set.Finite.mem_toFinset _).2 hmem)
  choose γ hγU hγ1 hγ2 using genus_local σ hσ hfix h L M hgen
  let T : Option S → Set (HeightOneSpectrum (𝓞 F)) := fun i => i.elim {w | w ∉ S} (fun v => {v.1})
  let γ' : Option S → GL n E := fun i => i.elim 1 (fun v => γ v.1)
  have hT : ∀ w, ∃! i, w ∈ T i := by
    intro w
    by_cases hw : w ∈ S
    · refine ⟨some ⟨w, hw⟩, rfl, ?_⟩
      rintro (_ | ⟨v, hv⟩) hi
      · exact absurd hw hi
      · have : w = v := hi
        subst this; rfl
    · refine ⟨none, hw, ?_⟩
      rintro (_ | ⟨v, hv⟩) hi
      · rfl
      · have : w = v := hi
        subst this; exact absurd hv hw
  refine glue_globLat σ (gram h) (fun i => indA (T i)) (indA_complete T hT) γ' ?_ L M
    (Module.Finite.iff_fg.2 hMfg) hMspan ?_ ?_
  · rintro (_ | v)
    · exact one_mem _
    · exact hγU v.1
  · rintro (_ | v) x hx
    · obtain ⟨c, hc, hc'⟩ := indA_div (T none) (D1 * D2) hSmem
      refine ⟨D1 * D2, c, hc, hc', ?_⟩
      show (algebraMap F E ((D1 * D2 : 𝓞 F) : F)) • ((((1 : GL n E)⁻¹ : GL n E) : Matrix n n E) *ᵥ x) ∈ L
      rw [inv_one, Units.val_one, Matrix.one_mulVec, mul_comm, algebraMap_coe_mul, ← smul_smul]
      exact smul_int_mem L D2 (h1 x hx)
    · obtain ⟨d, hd, hdx⟩ := hγ1 v.1 x hx
      obtain ⟨c, hc, hc'⟩ := indA_div (T (some v)) d (by
        intro w hw
        have : w = v.1 := hw
        rw [this]; exact hd)
      exact ⟨d, c, hc, hc', hdx⟩
  · rintro (_ | v) l hl
    · obtain ⟨c, hc, hc'⟩ := indA_div (T none) (D1 * D2) hSmem
      refine ⟨D1 * D2, c, hc, hc', ?_⟩
      show (algebraMap F E ((D1 * D2 : 𝓞 F) : F)) • (((1 : GL n E) : Matrix n n E) *ᵥ l) ∈ M
      rw [Units.val_one, Matrix.one_mulVec, algebraMap_coe_mul, ← smul_smul]
      exact smul_int_mem M D1 (h2 l hl)
    · obtain ⟨d, hd, hdx⟩ := hγ2 v.1 l hl
      obtain ⟨c, hc, hc'⟩ := indA_div (T (some v)) d (by
        intro w hw
        have : w = v.1 := hw
        rw [this]; exact hd)
      exact ⟨d, c, hc, hc', hdx⟩
end Formalism.MainNotions.Gaps.CC.Surj
