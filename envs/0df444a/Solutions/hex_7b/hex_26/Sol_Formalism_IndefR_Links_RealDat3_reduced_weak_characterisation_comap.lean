-- Prove2me | solution 1 for Formalism.IndefR.Links.RealDat3.reduced_weak_characterisation_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:01.000691+00:00
-- url     : https://prove2.me/submissions/95fd9fd8-21c2-490e-8a85-2585e4115df5

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_18.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksComap
import Theorems.hex_c9.hex_35.Thm_Formalism_IndefR_Links_LevCh_comap_is
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T T' : Type} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 2000000
namespace Formalism.IndefR.Links
namespace RealDat3
theorem _root_.solution {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T' D.R.m} {R : RealDat3 D A3 Ks} {F : Face3 D A3}
    (h : R.ReducedWeakCharacterisation F) {f : T → T'} (hf : Function.Injective f) {t0 : T} (h0 : f t0 = A3.A.μ0) (hex : R.toRealDat.ExLift f)
    (mu : HeightOneSpectrum (𝓞 D.what₂.LL) → T)
    (lam : Fin D.R.m → T → (A3.comap f t0).A.fam.base.Ix → InfinitePlace D.what₂.LL → ℝ) (phs : Fin D.R.m → ℂ)
    (lam3 : Fin D.R.m → T → (A3.comap f t0).fam3.base3.Ix → InfinitePlace D.what₂.LL → ℝ) :
    (R.comap f t0 mu R.twPl R.FW R.kap lam R.err0 phs lam3).ReducedWeakCharacterisation (F.comapLv f t0) := by
  obtain ⟨⟨hlev, hgrp, hfam, hmod, hch, hth⟩, hin, hY, hX, hP, hall⟩ := h
  refine ⟨⟨LevCh.comap_is hlev hf h0, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun t k hk => hY (f t) k hk, fun t => hX (f t),
    fun i t => hP i (f t), hall⟩
  · exact ⟨fun t q => hgrp.red_R (f t) q, fun i t q => hgrp.red_L i (f t) q, hgrp.levels, hgrp.record, hgrp.chiW⟩
  · obtain ⟨g, c0R, c0L, ht⟩ := hfam.tie
    exact ⟨⟨g, c0R, c0L, ht.comap f t0⟩, hfam.Sb, fun t PP => hfam.roots (f t) PP, hfam.pl_onto,
      fun t P => hfam.degR (f t) P, fun i t P => hfam.degL i (f t) P, fun i t P hP => hfam.muVal i (f t) P hP,
      fun P hP => hfam.etaVal P (by
        have hP' : P ∈ A3.A.ok (f t0) := hP
        rwa [h0] at hP')⟩
  · exact ⟨hmod.inf, hmod.vpos, hmod.cX, hmod.cV, hmod.prX, fun t => hmod.HX (f t), fun i t => hmod.HV i (f t), hmod.HE, hmod.HW,
      hmod.gE, hmod.gW, fun t x => hmod.jX (f t) x, fun i t x => hmod.jV i (f t) x, fun t j h2 => hmod.νY (f t) j h2,
      fun t => hmod.νY' (f t), hmod.ν0, fun t => hmod.νX (f t), fun i t => hmod.νV i (f t), hmod.νW, hmod.BV, hmod.order⟩
  · refine ⟨fun t k hk => hch.ωY (f t) k hk, fun t => hch.ωX (f t), fun t k hk => hch.vY (f t) k hk, fun t => hch.vX (f t),
      fun t k hk P => hch.ptY (f t) k hk P, fun t P => hch.ptX (f t) P, fun k hk => ?_, ?_, fun t k hk => hch.ioY (f t) k hk,
      fun t => hch.ioX (f t), fun t => hch.Th (f t)⟩
    · exact ⟨fun ⟨y, hy⟩ t => (hch.ItY k hk).1 (hex.ItY k hk ⟨y, hy⟩) (f t),
        fun hn => (hch.ItY k hk).2 fun ⟨y, hy⟩ => hn ⟨y, fun t => hy (f t)⟩⟩
    · exact ⟨fun ⟨y, hy⟩ t => hch.ItX.1 (hex.ItX ⟨y, hy⟩) (f t), fun hn => hch.ItX.2 fun ⟨y, hy⟩ => hn ⟨y, fun t => hy (f t)⟩⟩
  · refine ⟨fun i t => hth.ωP i (f t), fun i t => hth.vP i (f t), fun i t P => hth.pt_theta i (f t) P, fun i => ?_,
      fun i t => hth.thF i (f t), fun i t => hth.thG i (f t)⟩
    exact ⟨fun ⟨y, hy⟩ t => (hth.ioP i).1 (hex.ioP i ⟨y, hy⟩) (f t),
      fun hn => (hth.ioP i).2 fun ⟨y, hy⟩ => hn ⟨y, fun t => hy (f t)⟩⟩
  · exact ⟨⟨hin.tie.plI_inj, fun t Q => hin.tie.okI (f t) Q⟩, hin.onto, fun t => hin.hR (f t), fun i t => hin.hL i (f t), hin.SF⟩
end RealDat3
end Formalism.IndefR.Links
