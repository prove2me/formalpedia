-- Prove2me | solution 1 for Formalism.L2.G.ptEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:16:53.601542+00:00
-- url     : https://prove2.me/submissions/31fa73da-f133-4cff-a657-7825df5124c6

import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
import Theorems.hex_3a.hex_34.Thm_Formalism_L2_G_LocGood_isPt_sec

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
    (hs : Function.Surjective (fun c => (Quotient.mk'' (yc c) : Cls S))) : PtEx S G A yc := by
  intro i g
  set x : UPts σ J (FiniteAdeleRing (𝓞 F) F) := ⟨A.yG i, H.yG_mem i⟩ * H.sec (fun v => bc (A.phE v) A.B *
      bc ((A.eQ v : G.P.Qq v →+* (A.pl v).1.adicCompletion F)) (castGL A.rk (G.P.Qq v) (g v)) * (bc (A.phE v) A.B)⁻¹) with hx
  obtain ⟨c, hc⟩ := hs (Quotient.mk'' x)
  obtain ⟨h, hh, k, hk, e⟩ := (DoubleCoset.eq _ _ (yc c) x).1 hc
  obtain ⟨γ, hγ, eγ⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hh)
  refine ⟨c, γ, ⟨k.1, Subgroup.mem_subgroupOf.1 hk⟩, hγ, ?_⟩
  have e2 : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * (yc c).1 * k.1 = x.1 := by
    rw [eγ, e]; rfl
  rw [e2]
  exact H.isPt_sec i g
end Formalism.L2.G
