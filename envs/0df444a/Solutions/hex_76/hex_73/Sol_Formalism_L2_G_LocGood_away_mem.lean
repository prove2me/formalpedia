-- Prove2me | solution 1 for Formalism.L2.G.LocGood.away_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:22:19.294998+00:00
-- url     : https://prove2.me/submissions/2883f741-565e-4513-b205-19d5cd57708c

import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
import Theorems.hex_5b.hex_db.Thm_Formalism_L2_G_LocGood_exists_pl
import Theorems.hex_60.hex_e8.Thm_Formalism_L2_G_LocGood_away_at
import Theorems.hex_4e.hex_cc.Thm_Formalism_L2_G_LocGood_away_off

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
  {p : ℕ} {G : GAtP p}
open Formalism.L2.G.LocGood
variable {A : LocAt F E n G} (H : LocGood σ J A)
namespace Formalism.L2.G.LocGood
theorem _root_.solution (S : StepLevel F E σ J T f bad) (a : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (ha : a ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (haw : ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal → bc (prV (E := E) w) a ∈ S.Uloc w) :
    ((H.sec (ff A a) : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))⁻¹ * a ∈ S.U := by
  rw [S.U_eq]
  refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (H.sec (ff A a)).2) ha, fun w => ?_⟩
  by_cases hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal
  · obtain ⟨v, rfl⟩ := exists_pl A w hw
    rw [H.away_at a ha v]
    exact Subgroup.one_mem _
  · rw [H.away_off a w hw]
    exact haw w hw
end Formalism.L2.G.LocGood
