-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PStabEq.stab_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:47.144422+00:00
-- url     : https://prove2.me/submissions/0977d1be-aeee-4337-b70b-7e81a01c9b4a

import Definitions.hex_f6.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_KerLabelsMu
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Theorems.hex_3f.hex_2a.Thm_Formalism_MainNotions_G_CmpJ_PStabEq_fix_of_mem
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PStabEq
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p}
variable {A : LocAt F E n G} (S : StepLevel F E σ J T f bad)
variable {S}
variable (H : LocGood σ J A) (hW : LocInt A) (hH : LocHyp S A) (hHc : LocHypC S A) (hbad : ∀ w ∈ bad, ((p : ℕ) : 𝓞 F) ∉ w.asIdeal)
  (hA : A.ActB)
  (hΓ : ∀ i (γ : (G.lev i).Γ), (A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i ∈
        UPts σ J (FiniteAdeleRing (𝓞 F) F) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal → bc (prV (E := E) w)
        ((A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i) ∈ S.Uloc w)
  (hU : ∀ i (γ : (G.lev i).Γ), A.gamI i γ ∈ UJ (σ : E →+* E) J)
include H hW hH hHc hbad hA hΓ hU
namespace Formalism.MainNotions.G.CmpJ.PStabEq
theorem _root_.solution (i : G.comp) (hinj : Function.Injective (A.gamI i)) (hon : GamOnto S A i) (L : G.P.Tup)
    (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (hL : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)))
    (x : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (hx : A.IsPt i g x.1) :
    Function.Bijective (fun γ : {γ : (G.lev i).Γ // (G.lev i).smul γ L = L} =>
      (⟨A.gamI i γ.1, hU i γ.1, fix_mem H hW hH hbad hA hΓ hU i L g hL x hx γ.1 γ.2⟩ : StabAt S x.1)) := by
  refine ⟨fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)), fun δ => ?_⟩
  obtain ⟨δ, hδ, hδx⟩ := δ
  have hoff : ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal →
      bc (prV (E := E) w) ((A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) δ * A.yG i) ∈ S.Uloc w := by
    intro w hw
    have h1 := ((S.U_eq _).1 hδx).2 w
    rw [map_mul, map_mul, map_inv, hx.1 w hw] at h1
    rw [map_mul, map_mul, map_inv]
    exact h1
  obtain ⟨γ, rfl⟩ := hon δ hδ hoff
  exact ⟨⟨γ, fix_of_mem H hW hHc hA hΓ i L g hL x hx γ hδx⟩, rfl⟩
end Formalism.MainNotions.G.CmpJ.PStabEq
