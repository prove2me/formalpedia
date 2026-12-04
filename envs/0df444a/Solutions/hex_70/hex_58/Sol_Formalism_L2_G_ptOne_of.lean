-- Prove2me | solution 1 for Formalism.L2.G.ptOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:15:16.116212+00:00
-- url     : https://prove2.me/submissions/4c0f476f-f1ea-4fa8-a300-a8c0ecebfc6a

import Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
import Definitions.hex_ae.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsLat
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Theorems.hex_1d.hex_1b.Thm_Formalism_L2_G_int_of_stab
import Theorems.hex_b2.hex_45.Thm_Formalism_L2_G_Cmp_colSpan_eq
import Theorems.hex_5a.hex_82.Thm_Formalism_L2_G_Cmp_gMap_std_eq_iff
import Theorems.hex_36.hex_02.Thm_Formalism_L2_G_Cmp_stabStd_iff
import Theorems.hex_5b.hex_db.Thm_Formalism_L2_G_LocGood_exists_pl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p} {A : LocAt F E n G}
namespace Formalism.L2.G
theorem _root_.solution (S : StepLevel F E σ J T f bad) (hW : LocInt A) (hH : LocHyp S A)
    (hbad : ∀ w ∈ bad, ((p : ℕ) : 𝓞 F) ∉ w.asIdeal) : PtOne S G A := by
  intro i L g g' x x' hL hL' hx hx'
  have hoff : ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal → bc (prV (E := E) w) (x.1⁻¹ * x'.1) = 1 := by
    intro w hw
    rw [map_mul, map_inv, hx.1 w hw, hx'.1 w hw, inv_mul_cancel]
  have hmem : x.1⁻¹ * x'.1 ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F) := Subgroup.mul_mem _ (Subgroup.inv_mem _ x.2) x'.2
  have hU : x.1⁻¹ * x'.1 ∈ S.U := by
    rw [S.U_eq]
    refine ⟨hmem, fun w => ?_⟩
    by_cases hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal
    · obtain ⟨v, rfl⟩ := LocGood.exists_pl A w hw
      have hst : (g v)⁻¹ * g' v ∈ stabStd (k := G.P.m + 1) (Qq := G.P.Qq v) (G.P.W v) := by
        rw [← gMap_std_eq_iff, ← colSpan_eq, ← colSpan_eq, ← hL v, ← hL' v]
      have e : (bc (A.phE v) A.B)⁻¹ * bc (A.ph v) (bc (prV (E := E) (A.pl v).1) (x.1⁻¹ * x'.1)) * bc (A.phE v) A.B =
          bc ((A.eQ v : G.P.Qq v →+* (A.pl v).1.adicCompletion F)) (castGL A.rk (G.P.Qq v) ((g v)⁻¹ * g' v)) := by
        rw [map_mul, map_mul, map_inv, map_inv, hx.2 v, hx'.2 v, map_mul, map_mul, map_inv, map_inv]
        group
      obtain ⟨h1, h2⟩ := (stabStd_iff _ _).1 hst
      refine hH v _ (Formalism.UG.P.afsplit_bc_mem σ J (A.pl v).1 _ hmem) ?_ ?_
      · rw [e]
        exact int_of_stab hW v _ h1
      · rw [e, ← map_inv, ← map_inv]
        exact int_of_stab hW v _ h2
    · rw [hoff w hw]
      exact Subgroup.one_mem _
  refine ⟨⟨_, hU⟩, by group, ?_⟩
  rw [S.chi_triv ⟨_, hU⟩ fun w hw => hoff w (hbad w hw)]
  rfl
end Formalism.L2.G
