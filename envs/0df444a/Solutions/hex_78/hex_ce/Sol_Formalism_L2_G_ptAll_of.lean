-- Prove2me | solution 1 for Formalism.L2.G.ptAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:43:04.689599+00:00
-- url     : https://prove2.me/submissions/affe427c-dbc4-46d4-b14a-b441d1e20cb0

import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
import Theorems.hex_76.hex_73.Thm_Formalism_L2_G_LocGood_away_mem
import Theorems.hex_3a.hex_34.Thm_Formalism_L2_G_LocGood_isPt_sec
import Theorems.hex_23.hex_bb.Thm_Formalism_L2_G_LocGood_exists_bases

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
variable {cls : Type} {A : LocAt F E n G}
namespace Formalism.L2.G
theorem _root_.solution (H : LocGood σ J A) (S : StepLevel F E σ J T f bad) (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (hcomp : ∀ x : UPts σ J (FiniteAdeleRing (𝓞 F) F), ∃ (i : G.comp) (γ : GL (Fin n) E)
      (a : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)), γ ∈ UJ (σ : E →+* E) J ∧ a ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F) ∧
      x.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * A.yG i * a ∧
      ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal → bc (prV (E := E) w) a ∈ S.Uloc w) : PtAll S G A yc := by
  intro c
  obtain ⟨i, γ, a, hγ, ha, e, haw⟩ := hcomp (yc c)
  obtain ⟨g, hg⟩ := LocGood.exists_bases A (LocGood.ff A a)
  have hκ := S.U.inv_mem (H.away_mem S a ha haw)
  refine ⟨i, g, γ⁻¹, ⟨_, hκ⟩, Subgroup.inv_mem _ hγ, ?_⟩
  have e2 : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ⁻¹ * (yc c).1 *
      (((H.sec (LocGood.ff A a) : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))⁻¹ * a)⁻¹ =
      A.yG i * (H.sec (LocGood.ff A a) : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) := by
    rw [e, map_inv]; group
  rw [e2]
  have := H.isPt_sec i g
  rwa [funext hg] at this
end Formalism.L2.G
