-- Prove2me | solution 1 for SymQStab.Half.Certificate.Check2_Theorem51
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:52:39.63991+00:00
-- url     : https://prove2.me/submissions/839c9a26-302b-4afa-a9fe-64f266fc17a1


/-
Copyright 2026 Google LLC.
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Adapted the released assembly to use the registered certificate lemmas.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Theorems.hex_ab.hex_1e.Thm_SymQStab_Half_Certificate_Check2_Reg123_Ball
import Theorems.hex_d9.hex_cc.Thm_SymQStab_Half_Certificate_Check2_Reg4_4a
import Theorems.hex_42.hex_67.Thm_SymQStab_Half_Certificate_Check2_Reg4_4b
import Theorems.hex_7c.hex_07.Thm_SymQStab_Half_Certificate_Check2_Reg4_Common
import Theorems.hex_ef.hex_e3.Thm_SymQStab_Half_Certificate_Check2_Regions123
import Theorems.hex_63.hex_1f.Thm_SymQStab_Half_Certificate_Kernel_Check0
import Theorems.hex_1e.hex_6c.Thm_SymQStab_Half_Certificate_check2Bands
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Definitions.hex_6e.hex_59.Def_YuHalf_Kernel_Defs
import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_77.hex_43.Def_YuHalf_Cert_JetSound
import Definitions.hex_a6.hex_d3.Def_YuHalf_Cert_Check0Eval
import Definitions.hex_b7.hex_fd.Def_YuHalf_Cert_Check1Eval
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval
import Definitions.hex_4b.hex_46.Def_YuHalf_Cert_Check3Eval
import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_96.hex_f7.Def_QStab_Stage2_Induction
import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
import Definitions.hex_be.hex_ab.Def_YuHalf_Interface_Kernel_Check0
import Definitions.hex_47.hex_f4.Def_YuHalf_Interface_Profile_IsoProfile
import Definitions.hex_46.hex_2d.Def_YuHalf_Interface_Profile_Check1
import Definitions.hex_98.hex_01.Def_YuHalf_Interface_Check2_Reg123_Ball
import Definitions.hex_8a.hex_58.Def_YuHalf_Interface_Check2_Regions123
import Definitions.hex_1d.hex_3d.Def_YuHalf_Interface_Check2_Reg4_Common
import Definitions.hex_3f.hex_e7.Def_YuHalf_Interface_Duality_CSReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
open YuHalf.Check2

namespace YuHalf.Check2
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
private theorem B.add_ok : (∀ {a b : B} (h : (B.add a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.1
private theorem B.lowerBall_ok : (∀ {a : B} (h : a.lowerBall.ok = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.lt_ok : (∀ {a b : B} (h : B.lt a b = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.1
private theorem B.mul_ok : (∀ {a b : B} (h : (B.mul a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.pos_ok : (∀ {a : B} (h : B.pos a = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.1
private theorem B.upperBall_ok : (∀ {a : B} (h : a.upperBall.ok = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.midPt : (∀ {a b : B} (ha : BExact a) (hb : BExact b), BExact (B.midPt a b)) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.upperBall : (∀ {a : B} (hok : a.ok = true), BExact a.upperBall) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_mid : (∀ (a : B), Bmem a a.mid) := SymQStab.Half.Certificate.Check2_Reg4_Common.1
private theorem C2Cover_sound_band : (∀ {b : BandSpec} (hb : b.Valid)
    {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 : B} {u0 u1 d : ℝ}
    (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hEx0 : ExactPt a0 ∧ ExactPt b0)
    (hEx1 : ExactPt a1 ∧ ExactPt b1)
    (hBox0 : a0.lbOf ≤ u0 ∧ u0 ≤ b0.ubOf)
    (hBox1 : a1.lbOf ≤ u1 ∧ u1 ≤ b1.ubOf)
    (hCov : C2Cover leafFn a0 b0 a1 b1 b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag,
      ExactPt x0 ∧ ExactPt y0 → ExactPt x1 ∧ ExactPt y1 →
      LeafDBounds x2 y2 d →
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      Box3 x0 y0 x1 y1 x2 y2 u0 u1 d → P u0 u1 d), P u0 u1 d) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ExactPt.lbOf_eq_ubOf : (∀ {a : B} (h : ExactPt a), a.lbOf = a.ubOf) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem checkReg1_sound : (∀ {b : BandSpec} (hb : b.Valid)
    (h1 : checkReg1 b.al.toB b.mu.toB = true)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1 / 256), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) := SymQStab.Half.Certificate.Check2_Regions123.2.1
private theorem checkReg4aLeaf_sound : (∀ {b : BandSpec} (hb : b.Valid)
    {ma mb za zb dlB dhB : B} {tag : Nat} {m z d : ℝ}
    (hd0 : 0 < d) (hz0 : 0 < z)
    (hExM : ExactPt ma ∧ ExactPt mb)
    (hExZ : ExactPt za ∧ ExactPt zb)
    (hD : LeafDBounds dlB dhB d)
    (hEval : checkReg4aLeaf b.al.toB b.mu.toB ma mb za zb dlB dhB tag = true)
    (hBox : Box3 ma mb za zb dlB dhB m z d), TwoPtIneq b.alR b.muR b.lamR (m - z / 2) (m + z / 2) d) := SymQStab.Half.Certificate.Check2_Reg4_4a
private theorem checkReg4bLeaf_sound : (∀ {b : BandSpec} (hb : b.Valid)
    {p0a p0b p1a p1b dlB dhB : B} {tag : Nat} {p0 p1 d : ℝ}
    (hd0 : 0 < d) (hp01 : p0 ≤ p1)
    (h4a_done : ∀ q0 q1 : ℝ,
      (let m := (q0 + q1) / 2
       let z := q1 - q0
       0 ≤ z ∧ (
         (3 / 1024 ≤ m ∧ m ≤ 1 / 32 ∧ z ≤ 1 / 512) ∨
         (1 / 32 ≤ m ∧ m ≤ 1 / 8 ∧ z ≤ 1 / 128) ∨
         (1 / 8 ≤ m ∧ m ≤ 7 / 8 ∧ z ≤ 1 / 16) ∨
         (7 / 8 ≤ m ∧ m ≤ 31 / 32 ∧ z ≤ 1 / 128) ∨
         (31 / 32 ≤ m ∧ m ≤ 1009 / 1024 ∧ z ≤ 1 / 512))) →
      TwoPtIneq b.alR b.muR b.lamR q0 q1 d)
    (hEx0 : ExactPt p0a ∧ ExactPt p0b)
    (hEx1 : ExactPt p1a ∧ ExactPt p1b)
    (hD : LeafDBounds dlB dhB d)
    (hEval : checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB p0a p0b p1a p1b dlB dhB tag = true)
    (hBox : Box3 p0a p0b p1a p1b dlB dhB p0 p1 d), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) := SymQStab.Half.Certificate.Check2_Reg4_4b.2.2
private theorem reg2_sound : (∀ {b : BandSpec} (hb : b.Valid)
    (h2 : C2Cover
      (checkReg2Leaf b.al.toB b.mu.toB b.lam.toB
        (B.add B.one (B.mul B.two (B.sqrt (B.mul b.al.toB (B.sub B.one b.al.toB))))))
      B.zero B.one B.zero tQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 63 / 64 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) := SymQStab.Half.Certificate.Check2_Regions123.2.2.1
private theorem reg3ab_quad_sound : (∀ {b : BandSpec} (hb : b.Valid)
    (h3a : C2Cover (checkReg3aQuadLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero pMid B.zero (B.ofInt 1024) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h3b : C2Cover (fun p0a p0b va vb _ _ tag =>
        checkReg3bQuadLeaf b.al.toB b.mu.toB p0a p0b va vb b.dLo.toB.lowerBall b.dHi.toB.upperBall tag)
      B.zero pMid B.zero delta1 b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) := SymQStab.Half.Certificate.Check2_Regions123.2.2.2.2.1
private theorem reg3ab_smooth_sound : (∀ {b : BandSpec} (hb : b.Valid)
    (hdLo : 5 / 1000 ≤ b.dLoR)
    (h3 : C2Cover (checkReg3aSmoothLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) := SymQStab.Half.Certificate.Check2_Regions123.2.2.2.1
private theorem reg3c_sound : (∀ {b : BandSpec} (hb : b.Valid)
    (h3c : C2Cover (checkReg3cLeaf b.al.toB b.mu.toB b.lam.toB)
      pMid pQuad (B.sub B.one delta1) B.one b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 1 / 2 ≤ p0 ∧ p0 ≤ 63 / 64 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) := SymQStab.Half.Certificate.Check2_Regions123.2.2.2.2.2
private theorem twoPtIneq_diag : (∀ (al mu lam p d : ℝ), TwoPtIneq al mu lam p p d) := SymQStab.Half.Certificate.Check2_Regions123.1
end YuHalf.Check2

namespace YuHalf.Kernel
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval
private theorem allBands_length : (allBands.length = 19) := SymQStab.Half.Certificate.Kernel_Check0.1
private theorem band_valid : (∀ (i : Fin 19), (allBands.get (i.cast (by rfl))).Valid) := SymQStab.Half.Certificate.Kernel_Check0.2.1
end YuHalf.Kernel

namespace YuHalf.Cert
private theorem all_check2_bands : (∀ (i : Fin 19), YuHalf.Cert.Check2Eval.C2BandHolds (YuHalf.Cert.KernelEval.allBands.get (i.cast rfl))) := SymQStab.Half.Certificate.check2Bands
end YuHalf.Cert

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

private theorem exactPt_bounds {c : B} {v : ℝ} (hc : ExactPt c) (hmem : Bmem c v) :
    c.lbOf = v ∧ c.ubOf = v := by
  have h := (Bin_iff_Icc c v).mp (hmem hc.2)
  have heq := hc.lbOf_eq_ubOf
  exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

private theorem reg4a_strip_sound {b : BandSpec} (hb : b.Valid)
    {ma mb zb : B} {maR mbR zbR p0 p1 d : ℝ}
    (hExMa : ExactPt ma) (hExMb : ExactPt mb) (hExZb : ExactPt zb)
    (hMemMa : Bmem ma maR) (hMemMb : Bmem mb mbR) (hMemZb : Bmem zb zbR)
    (hCov : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
      ma mb B.zero zb b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hz0 : 0 < p1 - p0)
    (hmLo : maR ≤ (p0 + p1) / 2) (hmHi : (p0 + p1) / 2 ≤ mbR)
    (hzHi : p1 - p0 ≤ zbR) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  have hExZ0 : ExactPt B.zero := ⟨by decide +kernel, by decide +kernel⟩
  have hMa := (exactPt_bounds hExMa hMemMa).1
  have hMb := (exactPt_bounds hExMb hMemMb).2
  have hZa := (exactPt_bounds hExZ0 Bmem_zero).1
  have hZb := (exactPt_bounds hExZb hMemZb).2
  let m := (p0 + p1) / 2
  let z := p1 - p0
  have hIneq : TwoPtIneq b.alR b.muR b.lamR (m - z / 2) (m + z / 2) d :=
    C2Cover_sound_band hb
      (P := fun m' z' d' => TwoPtIneq b.alR b.muR b.lamR (m' - z' / 2) (m' + z' / 2) d')
      hd ⟨hExMa, hExMb⟩ ⟨hExZ0, hExZb⟩
      ⟨by rw [hMa]; exact hmLo, by rw [hMb]; exact hmHi⟩
      ⟨by rw [hZa]; exact hz0.le, by rw [hZb]; exact hzHi⟩
      hCov
      (fun _ _ _ _ _ _ _ hMx hZx hLeafD hEval hBox =>
        checkReg4aLeaf_sound hb hd.1 hz0 hMx hZx hLeafD hEval hBox)
  have e0 : m - z / 2 = p0 := by dsimp only [m, z]; ring
  have e1 : m + z / 2 = p1 := by dsimp only [m, z]; ring
  rwa [e0, e1] at hIneq

/-! ## Region 4a: Five Diagonal Strips in `(m, z)` Coordinates -/

def InReg4aUnion (p0 p1 : ℝ) : Prop :=
  let m := (p0 + p1) / 2
  let z := p1 - p0
  0 ≤ z ∧ (
    (3 / 1024 ≤ m ∧ m ≤ 1 / 32 ∧ z ≤ 1 / 512) ∨
    (1 / 32 ≤ m ∧ m ≤ 1 / 8 ∧ z ≤ 1 / 128) ∨
    (1 / 8 ≤ m ∧ m ≤ 7 / 8 ∧ z ≤ 1 / 16) ∨
    (7 / 8 ≤ m ∧ m ≤ 31 / 32 ∧ z ≤ 1 / 128) ∨
    (31 / 32 ≤ m ∧ m ≤ 1009 / 1024 ∧ z ≤ 1 / 512))

theorem reg4a_sound {b : BandSpec} (hb : b.Valid)
    (h4a0 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
      (B.ofRat 3 1024) (B.ofRat 1 32) B.zero (B.ofRat 1 512) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h4a1 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
      (B.ofRat 1 32) (B.ofRat 1 8) B.zero (B.ofRat 1 128) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h4a2 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
      (B.ofRat 1 8) (B.ofRat 7 8) B.zero (B.ofRat 1 16) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h4a3 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
      (B.ofRat 7 8) (B.ofRat 31 32) B.zero (B.ofRat 1 128) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h4a4 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
      (B.ofRat 31 32) (B.ofRat 1009 1024) B.zero (B.ofRat 1 512) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : InReg4aUnion p0 p1) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  rcases lt_or_eq_of_le hp.1 with hz0 | hz0
  · rcases hp.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact reg4a_strip_sound hb
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        (by simpa using Bmem_ofRat 3 1024)
        (by simpa using Bmem_ofRat 1 32)
        (by simpa using Bmem_ofRat 1 512)
        h4a0 hd hz0 h1 h2 h3
    · exact reg4a_strip_sound hb
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        (by simpa using Bmem_ofRat 1 32)
        (by simpa using Bmem_ofRat 1 8)
        (by simpa using Bmem_ofRat 1 128)
        h4a1 hd hz0 h1 h2 h3
    · exact reg4a_strip_sound hb
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        (by simpa using Bmem_ofRat 1 8)
        (by simpa using Bmem_ofRat 7 8)
        (by simpa using Bmem_ofRat 1 16)
        h4a2 hd hz0 h1 h2 h3
    · exact reg4a_strip_sound hb
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        (by simpa using Bmem_ofRat 7 8)
        (by simpa using Bmem_ofRat 31 32)
        (by simpa using Bmem_ofRat 1 128)
        h4a3 hd hz0 h1 h2 h3
    · exact reg4a_strip_sound hb
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        (by simpa using Bmem_ofRat 31 32)
        (by simpa using Bmem_ofRat 1009 1024)
        (by simpa using Bmem_ofRat 1 512)
        h4a4 hd hz0 h1 h2 h3
  · have heq : p1 = p0 := by linarith
    exact heq ▸ twoPtIneq_diag b.alR b.muR b.lamR p0 d

/-! ## Region 4b: Compact Off-Diagonal Body Modulo Region 4a -/

private theorem reg4b_rect_sound {b : BandSpec} (hb : b.Valid)
    {p0a p0b p1a p1b : B} {p0aR p0bR p1aR p1bR p0 p1 d : ℝ}
    (h4a_done : ∀ q0 q1 : ℝ, InReg4aUnion q0 q1 → TwoPtIneq b.alR b.muR b.lamR q0 q1 d)
    (hEx0 : ExactPt p0a ∧ ExactPt p0b) (hEx1 : ExactPt p1a ∧ ExactPt p1b)
    (hMem0a : Bmem p0a p0aR) (hMem0b : Bmem p0b p0bR)
    (hMem1a : Bmem p1a p1aR) (hMem1b : Bmem p1b p1bR)
    (hCov : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
      p0a p0b p1a p1b b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp01 : p0 ≤ p1)
    (hb0 : p0aR ≤ p0 ∧ p0 ≤ p0bR) (hb1 : p1aR ≤ p1 ∧ p1 ≤ p1bR) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  have h0a := (exactPt_bounds hEx0.1 hMem0a).1
  have h0b := (exactPt_bounds hEx0.2 hMem0b).2
  have h1a := (exactPt_bounds hEx1.1 hMem1a).1
  have h1b := (exactPt_bounds hEx1.2 hMem1b).2
  exact C2Cover_sound_band hb (P := fun q0 q1 d' => TwoPtIneq b.alR b.muR b.lamR q0 q1 d')
    hd hEx0 hEx1
    ⟨by rw [h0a]; exact hb0.1, by rw [h0b]; exact hb0.2⟩
    ⟨by rw [h1a]; exact hb1.1, by rw [h1b]; exact hb1.2⟩
    hCov
    (fun _ _ _ _ _ _ _ hX0 hX1 hLeafD hEval hBox =>
      checkReg4bLeaf_sound hb hd.1 hp01 h4a_done hX0 hX1 hLeafD hEval hBox)

theorem reg4b_sound {b : BandSpec} (hb : b.Valid)
    {p0 p1 d : ℝ}
    (h4a_done : ∀ q0 q1 : ℝ, InReg4aUnion q0 q1 → TwoPtIneq b.alR b.muR b.lamR q0 q1 d)
    (h4b0 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero delta0 delta0 (B.sub B.one delta1) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h4b1 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
      delta0 pQuad pQuad (B.sub B.one delta1) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h4b2 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
      delta0 pQuad delta0 pQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ p1 ∧ p0 ≤ 63 / 64 ∧ 1 / 256 ≤ p1 ∧ p1 ≤ 255 / 256) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  have hEx0 : ExactPt B.zero := ⟨by decide +kernel, by decide +kernel⟩
  have hExD0 : ExactPt delta0 := ⟨by decide +kernel, by decide +kernel⟩
  have hExPQ : ExactPt pQuad := ⟨by decide +kernel, by decide +kernel⟩
  have hExD1 : ExactPt (B.sub B.one delta1) := ⟨by decide +kernel, by decide +kernel⟩
  have hMemD0 : Bmem delta0 (1 / 256) := by simpa [delta0] using Bmem_ofRat 1 256
  have hMemPQ : Bmem pQuad (63 / 64) := by simpa [pQuad] using Bmem_ofRat 63 64
  have hMemD1 : Bmem (B.sub B.one delta1) (255 / 256) := by
    have h := Bmem_sub Bmem_one (by simpa [delta1] using Bmem_ofRat 1 256 : Bmem delta1 (1 / 256))
    norm_num at h
    exact h
  obtain ⟨hp0, hp01, hp0_hi, hp1_lo, hp1_hi⟩ := hp
  by_cases hc0 : p0 ≤ 1 / 256
  · exact reg4b_rect_sound hb h4a_done ⟨hEx0, hExD0⟩ ⟨hExD0, hExD1⟩
      Bmem_zero hMemD0 hMemD0 hMemD1 h4b0 hd hp01 ⟨hp0, hc0⟩ ⟨hp1_lo, hp1_hi⟩
  · by_cases hc1 : 63 / 64 ≤ p1
    · exact reg4b_rect_sound hb h4a_done ⟨hExD0, hExPQ⟩ ⟨hExPQ, hExD1⟩
        hMemD0 hMemPQ hMemPQ hMemD1 h4b1 hd hp01 ⟨by linarith, hp0_hi⟩ ⟨hc1, hp1_hi⟩
    · exact reg4b_rect_sound hb h4a_done ⟨hExD0, hExPQ⟩ ⟨hExD0, hExPQ⟩
        hMemD0 hMemPQ hMemD0 hMemPQ h4b2 hd hp01 ⟨by linarith, hp0_hi⟩ ⟨hp1_lo, by linarith⟩

/-! ## Theorem 5.1 Across All 19 Certified Bands -/

private theorem ite_true_else_false {c : Prop} [Decidable c] {t : Bool}
    (h : (if c then t else false) = true) : c ∧ t = true := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact ⟨hc, h⟩
  · rw [if_neg hc] at h; cases h

private theorem evalC2Tree_leftmost {leafFn : B → B → B → B → B → B → Nat → Bool}
    {a0 b0 a1 b1 a2 b2 : B} {t : C2Tree}
    (h : evalC2Tree leafFn a0 b0 a1 b1 a2 b2 t = true) :
    ∃ y0 y1 y2 tag, leafFn a0 y0 a1 y1 a2 y2 tag = true := by
  induction t generalizing b0 b1 b2 with
  | lf tag => exact ⟨b0, b1, b2, tag, h⟩
  | spX l _ ih _ =>
    simp only [evalC2Tree, band_eq_true_iff] at h
    exact ih h.1
  | spY l _ ih _ =>
    simp only [evalC2Tree, band_eq_true_iff] at h
    exact ih h.1
  | spZ l _ ih _ =>
    simp only [evalC2Tree, band_eq_true_iff] at h
    exact ih h.1

private theorem C2Cover_leftmost {leafFn : B → B → B → B → B → B → Nat → Bool}
    {a0 b0 a1 b1 a2 b2 : B}
    (h : C2Cover leafFn a0 b0 a1 b1 a2 b2) :
    ∃ y0 y1 y2 tag, leafFn a0 y0 a1 y1 a2 y2 tag = true := by
  induction h with
  | tree _ hEval => exact evalC2Tree_leftmost hEval
  | spX _ _ ihL _ => exact ihL
  | spY _ _ ihL _ => exact ihL
  | spZ _ _ ihL _ => exact ihL

private theorem smooth_leaf_guards {al mu lam s0a s0b sva svb da db : B} {tag : Nat}
    (h : checkReg3aSmoothLeaf al mu lam s0a s0b sva svb da db tag = true) :
    B.lt (B.sq s0b.upperBall).upperBall
      (B.sub B.one (B.sq svb.upperBall).upperBall).lowerBall = true ∧
    B.pos (B.add (B.mul (B.sub B.one da.lowerBall) (B.sq s0a.lowerBall).lowerBall)
      (B.mul da.lowerBall (B.sub B.one (B.sq svb.upperBall).upperBall).lowerBall)).lowerBall = true := by
  let s0Lo := s0a.lowerBall
  let s0Hi := s0b.upperBall
  let svLo := sva.lowerBall
  let svHi := svb.upperBall
  let daLo := da.lowerBall
  let dbHi := db.upperBall
  let s0m := B.midPt s0Lo s0Hi
  let svm := B.midPt svLo svHi
  let dm  := B.midPt daLo dbHi
  let hs0 := B.max (B.sub s0Hi s0m).upperBall (B.sub s0m s0Lo).upperBall
  let hsv := B.max (B.sub svHi svm).upperBall (B.sub svm svLo).upperBall
  let hd  := B.max (B.sub dbHi dm).upperBall (B.sub dm daLo).upperBall
  let p0m := B.sq s0m
  let p1m := B.sub B.one (B.sq svm)
  let zm  := B.sub p1m p0m
  let g0m := GArb p0m
  let g1m := GArb p1m
  let dmVal := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dm zm)))
    (GArb (B.sub p1m (B.mul dm zm)))) g0m) g1m) B.two
  let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
  let shm := B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))
  let sm  := sArb dm
  let pmVal := B.sub (B.mul dmVal (B.add spm (B.mul lam dmVal)))
    (B.mul mu (B.mul (B.sq sm) (B.sq shm)))
  let p0a := (B.sq s0Lo).lowerBall
  let p0b := (B.sq s0Hi).upperBall
  let va  := (B.sq svLo).lowerBall
  let vb  := (B.sq svHi).upperBall
  let p1a := (B.sub B.one vb).lowerBall
  let p1b := (B.sub B.one va).upperBall
  let zLoPt := B.sub p1a p0b
  let zHiPt := B.sub p1b p0a
  let dLoVal := (B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul daLo zLoPt)))
    (GArb (B.sub p1a (B.mul daLo zLoPt)))) (GArb p0b)) (GArb p1a)) B.two).lowerBall
  let dHiVal := (B.div (B.sub (B.sub (B.add (GArb (B.add p0a (B.mul dbHi zHiPt)))
    (GArb (B.sub p1b (B.mul dbHi zHiPt)))) (GArb p0a)) (GArb p1b)) B.two).upperBall
  let s0Iv := B.hull s0Lo s0Hi
  let svIv := B.hull svLo svHi
  let dIv  := B.hull daLo dbHi
  let dBigIv := B.hull dLoVal dHiVal
  let pdLo := (B.add (B.mul (B.sub B.one daLo) p0a) (B.mul daLo p1a)).lowerBall
  let pdHi := (B.add (B.mul (B.sub B.one dbHi) p0b) (B.mul dbHi p1b)).upperBall
  let p1dLo := (B.add (B.mul dbHi p0a) (B.mul (B.sub B.one dbHi) p1a)).lowerBall
  let p1dHi := (B.add (B.mul daLo p0b) (B.mul (B.sub B.one daLo) p1b)).upperBall
  let gpPd  := GDerivSafe pdLo pdHi
  let gpP1d := GDerivSafe p1dLo p1dHi
  let gp0   := GDerivSafe p0a p0b
  let gpv   := GDerivSafe va vb
  let dg0Ds0 := B.mul (B.mul B.two s0Iv) gp0
  let dg1Dsv := B.sub (B.mul B.four (B.sub B.one (B.div svIv (B.sqrt (B.sub B.one (B.sq svIv))))))
    (B.mul (B.mul B.two svIv) gpv)
  let dDDs0 := B.mul s0Iv (B.sub (B.add (B.mul (B.sub B.one dIv) gpPd) (B.mul dIv gpP1d)) gp0)
  let dDDsv := B.sub (B.mul (B.neg svIv) (B.add (B.mul dIv gpPd) (B.mul (B.sub B.one dIv) gpP1d)))
    (B.div dg1Dsv B.two)
  let zIv := B.hull zLoPt zHiPt
  let dDDd := B.div (B.mul zIv (B.sub gpPd gpP1d)) B.two
  let dSpDs0 := B.mul (B.sub B.one al) dg0Ds0
  let dSpDsv := B.mul al dg1Dsv
  let dshDs0 := B.mul (B.mul (B.neg B.two) s0Iv) (B.sub B.one (B.div gp0 fourL))
  let dshDsv := B.sub (B.mul (B.neg B.two) svIv) (B.div dg1Dsv fourL)
  let g0Iv := GValEncl p0a p0b
  let g1Iv := GValEncl p1a p1b
  let spIv := B.add (B.mul al g1Iv) (B.mul (B.sub B.one al) g0Iv)
  let shIv := shEnclNonneg p0a p0b p1a p1b
  let sIv  := B.hull (sArb daLo).lowerBall (sArb dbHi).upperBall
  let sPrimeIv := B.sub (B.div B.one (B.sqrt dIv)) (B.div B.one (B.sqrt (B.sub B.one dIv)))
  let dtFac := B.add spIv (B.mul (B.mul B.two lam) dBigIv)
  let twoMuS2Sh := B.mul (B.mul B.two mu) (B.mul (B.sq sIv) shIv)
  let dPDs0 := B.sub (B.add (B.mul dtFac dDDs0) (B.mul dBigIv dSpDs0)) (B.mul twoMuS2Sh dshDs0)
  let dPDsv := B.sub (B.add (B.mul dtFac dDDsv) (B.mul dBigIv dSpDsv)) (B.mul twoMuS2Sh dshDsv)
  let dPDd  := B.sub (B.mul dtFac dDDd)
    (B.mul (B.mul B.two mu) (B.mul (B.mul sIv sPrimeIv) (B.sq shIv)))
  let rad := B.add (B.mul dPDs0.absMax hs0) (B.add (B.mul dPDsv.absMax hsv) (B.mul dPDd.absMax hd))
  let pLo := B.sub pmVal.lowerBall rad
  have h' : (if band (B.pos pmVal) (band (B.pos dLoVal) (B.lt p0b p1a)) then
      if band (B.pos pdLo) (B.lt p1dHi B.one) then B.pos pLo else false
    else false) = true := h
  obtain ⟨hG1, hRest⟩ := ite_true_else_false h'
  obtain ⟨hG2, _⟩ := ite_true_else_false hRest
  exact ⟨(band_eq_true_iff.mp (band_eq_true_iff.mp hG1).2).2, (band_eq_true_iff.mp hG2).1⟩

private theorem exists_lbOf_witness {a : B} (hok : a.ok = true) :
    ∃ lo : ℝ, Bmem a.lowerBall lo ∧ (∀ x, Bmem a x → lo ≤ x) :=
  ⟨a.lbOf, Bmem_lowerBall_lbOf a, fun x hx => (Bin_iff_Icc a x).mp (hx hok) |>.1⟩

private theorem dLo_ge_of_smooth_cover {b : BandSpec}
    (hdec : decide (b.dLo.num * 1000 ≥ 5 * Int.ofNat b.dLo.den) = true)
    (h3 : C2Cover (checkReg3aSmoothLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall b.dHi.toB.upperBall) :
    5 / 1000 ≤ b.dLoR := by
  have hden_ne : b.dLo.den ≠ 0 := by
    intro hden
    obtain ⟨y0, y1, _, _, hLeaf⟩ := C2Cover_leftmost h3
    obtain ⟨hp0b_lt, hpdLo_pos⟩ := smooth_leaf_guards hLeaf
    clear hLeaf
    let daLo := b.dLo.toB.lowerBall.lowerBall
    let p0a := (B.sq B.zero.lowerBall).lowerBall
    let p0b := (B.sq y0.upperBall).upperBall
    let p1a := (B.sub B.one (B.sq y1.upperBall).upperBall).lowerBall
    let bPd := B.add (B.mul (B.sub B.one daLo) p0a) (B.mul daLo p1a)
    change B.lt p0b p1a = true at hp0b_lt
    change B.pos bPd.lowerBall = true at hpdLo_pos
    have hbPd_ok : bPd.ok = true := B.lowerBall_ok (B.pos_ok hpdLo_pos)
    have hdaLo_ok : daLo.ok = true := (B.mul_ok (B.add_ok hbPd_ok).2).1
    have hda_ok : b.dLo.toB.lowerBall.ok = true := B.lowerBall_ok hdaLo_ok
    have hdLo_ok : b.dLo.toB.ok = true := B.lowerBall_ok hda_ok
    have hp0b_ok : p0b.ok = true := (B.lt_ok hp0b_lt).1
    have hsq_ok : (B.sq y0.upperBall).ok = true := B.upperBall_ok hp0b_ok
    have hdLoR_zero : b.dLoR = 0 := by simp [BandSpec.dLoR, RatPair.toR, hden]
    have hdLo_mem0 : Bmem b.dLo.toB 0 := hdLoR_zero ▸ Bmem_RatPair_toB b.dLo
    obtain ⟨dLoLb, hdLoLb_mem, hdLoLb_le⟩ := exists_lbOf_witness hdLo_ok
    have hlb1 : dLoLb ≤ 0 := hdLoLb_le 0 hdLo_mem0
    obtain ⟨daLb, hdaLb_mem, hdaLb_le⟩ := exists_lbOf_witness hda_ok
    have hlb2 : daLb ≤ dLoLb := hdaLb_le dLoLb hdLoLb_mem
    have hdaLo_nonpos : daLb ≤ 0 := hlb2.trans hlb1
    have hp0a_eq : p0a = B.zero := by decide +kernel
    have hp0a_mem0 : Bmem p0a 0 := hp0a_eq.symm ▸ Bmem_zero
    have hsq_mem : Bmem (B.sq y0.upperBall) (y0.upperBall.mid ^ 2) :=
      Bmem_sq (Bmem_mid y0.upperBall)
    have hp0b_ge : y0.upperBall.mid ^ 2 ≤ (B.sq y0.upperBall).ubOf :=
      (Bin_iff_Icc _ _).mp (hsq_mem hsq_ok) |>.2
    have hp0b_nn : 0 ≤ (B.sq y0.upperBall).ubOf := (sq_nonneg _).trans hp0b_ge
    have hp0b_mem : Bmem p0b (B.sq y0.upperBall).ubOf := Bmem_upperBall_ubOf (B.sq y0.upperBall)
    have hp1a_gt : (B.sq y0.upperBall).ubOf < p1a.mid :=
      B.lt_sound hp0b_lt hp0b_mem (Bmem_mid p1a)
    have hp1a_pos : 0 < p1a.mid := lt_of_le_of_lt hp0b_nn hp1a_gt
    obtain ⟨bPdLb, hbPdLb_mem, hbPdLb_le⟩ := exists_lbOf_witness hbPd_ok
    have hbPd_mem : Bmem bPd ((1 - daLb) * 0 + daLb * p1a.mid) :=
      Bmem_add (Bmem_mul (Bmem_sub Bmem_one hdaLb_mem) hp0a_mem0)
        (Bmem_mul hdaLb_mem (Bmem_mid p1a))
    have hbPd_lb : bPdLb ≤ (1 - daLb) * 0 + daLb * p1a.mid := hbPdLb_le _ hbPd_mem
    rw [mul_zero, zero_add] at hbPd_lb
    have hbPd_pos : 0 < bPdLb := B.pos_sound hpdLo_pos hbPdLb_mem
    have hprod_nonpos : daLb * p1a.mid ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hdaLo_nonpos hp1a_pos.le
    linarith
  have hden_pos : (0 : ℝ) < (b.dLo.den : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden_ne)
  have hint : 5 * (b.dLo.den : ℤ) ≤ b.dLo.num * 1000 := by
    simpa only [Int.ofNat_eq_natCast, ge_iff_le] using of_decide_eq_true hdec
  have hreal : (5 : ℝ) * (b.dLo.den : ℝ) ≤ (b.dLo.num : ℝ) * 1000 := by
    exact_mod_cast hint
  unfold BandSpec.dLoR RatPair.toR
  rw [le_div_iff₀ hden_pos]
  linarith

theorem checkC2Band_sound {b : BandSpec} (hb : b.Valid)
    (hcert : C2BandHolds b)
    {p0 p1 d : ℝ} (hd0 : 0 < d) (hdLo : b.dLoR ≤ d) (hdHi : d ≤ b.dHiR)
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  have hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR := ⟨hd0, hdLo, hdHi⟩
  by_cases hR1 : p1 ≤ 1 / 256
  · exact checkReg1_sound hb hcert.ok1 ⟨hd0, hdHi⟩ ⟨hp0, hp01, hR1⟩
  · by_cases hR2 : 63 / 64 ≤ p0
    · exact reg2_sound hb hcert.reg2 hd ⟨hR2, hp01, hp1⟩
    · by_cases hR3 : 255 / 256 ≤ p1
      · by_cases hpMid : p0 ≤ 1 / 2
        · have h3ab := hcert.reg3ab
          cases hdec : decide (b.dLo.num * 1000 ≥ 5 * Int.ofNat b.dLo.den) with
          | false =>
            rw [if_neg (by rw [hdec]; decide)] at h3ab
            exact reg3ab_quad_sound hb h3ab.1 h3ab.2 hd ⟨hp0, hpMid, hR3, hp1⟩
          | true =>
            rw [if_pos hdec] at h3ab
            exact reg3ab_smooth_sound hb (dLo_ge_of_smooth_cover hdec h3ab) h3ab hd
              ⟨hp0, hpMid, hR3, hp1⟩
        · exact reg3c_sound hb hcert.reg3c hd ⟨by linarith, by linarith, hR3, hp1⟩
      · exact reg4b_sound hb
          (fun q0 q1 hq =>
            reg4a_sound hb hcert.reg4a0 hcert.reg4a1 hcert.reg4a2 hcert.reg4a3 hcert.reg4a4 hd hq)
          hcert.reg4b0 hcert.reg4b1 hcert.reg4b2 hd
          ⟨hp0, hp01, by linarith, by linarith, by linarith⟩

/-- **Theorem 5.1 (Pointwise Two-Point Inequality Across All 19 Bands).** -/
theorem theorem51_band (i : Fin 19) {p0 p1 d : ℝ}
    (hd0 : 0 < d)
    (hdLo : (allBands.get (i.cast allBands_length.symm)).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (i.cast allBands_length.symm)).dHiR)
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1) :
    let b := allBands.get (i.cast allBands_length.symm)
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d :=
  checkC2Band_sound (band_valid i) (YuHalf.Cert.all_check2_bands i) hd0 hdLo hdHi hp0 hp01 hp1

end YuHalf.Check2


theorem solution :
    (∀ (i : Fin 19) {p0 p1 d : ℝ}
    (hd0 : 0 < d)
    (hdLo : (allBands.get (i.cast (by rfl))).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (i.cast (by rfl))).dHiR)
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1), let b := allBands.get (i.cast (by rfl))
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d) := @YuHalf.Check2.theorem51_band
