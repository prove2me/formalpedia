-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:50.448431+00:00
-- url     : https://prove2.me/submissions/c0de4526-af76-463a-8fe6-3aced95125d6

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

theorem c4_B13_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B13_sub_45_p0 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14948106 27172826) (.lf 19133576 34796360)) (.spT (.lf 14889829 27006736) (.lf 19058981 34600549))) (.spT (.spC (.lf 14802866 26782060) (.lf 14802866 26782060)) (.lf 18947669 34331521))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p1 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14569078 26347298) (.lf 14569078 26347298)) (.lf 18836788 33999743)) (.spT (.spC (.lf 14470065 26070118) (.lf 14470065 26070118)) (.lf 18708771 33670556))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p2 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14371202 25811875) (.lf 14371202 25811875)) (.lf 18580948 33360386)) (.spT (.spC (.lf 14273344 25556003) (.lf 14273344 25556003)) (.lf 18454424 33053113))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p3 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14046621 25294322) (.lf 14046621 25294322)) (.lf 18346607 32747631)) (.spT (.spC (.lf 13950880 25041430) (.spT (.lf 11961257 21255900) (.lf 14046247 24986935))) (.lf 18221557 32443938))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p4 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 13879148 24811181) (.spT (.lf 11876672 21038762) (.lf 13946917 24743412))) (.lf 18127867 32175627)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p5 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11841709 20925203) (.lf 13905860 24618947)) (.spT (.lf 11795811 20824985) (.lf 13851961 24504412))) (.lf 18021959 31893206)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p6 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11737325 20723931) (.lf 13783281 24385115)) (.spT (.lf 11669085 20625014) (.lf 13703146 24264912))) (.lf 17863098 31628643)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p7 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11600845 20510555) (.lf 13623011 24129167)) (.spT (.lf 11544530 20448764) (.lf 13556879 24049810))) (.lf 17689670 31368501)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p8 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11512636 20344724) (.lf 13519426 23935822)) (.spT (.lf 11479071 20236948) (.lf 13480010 23817576))) (.lf 17572223 31113953)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p9 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11434319 20151483) (.lf 13427457 23718151)) (.spT (.lf 11395351 20052505) (.lf 13381696 23607018))) (.lf 17486672 30874409)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p10 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11356555 19953502) (.lf 13336138 23495914)) (.spT (.lf 11219465 19755991) (.lf 13297144 23391928))) (.lf 17384675 30636427)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_45_p11 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11186649 19674179) (.lf 13258251 23299482)) (.spT (.lf 11153876 19581220) (.lf 13219408 23195902))) (.lf 17316899 30399210)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_45 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 14948106 27172826) (.lf 19133576 34796360)) (.spT (.lf 14889829 27006736) (.lf 19058981 34600549))) (.spT (.spC (.lf 14802866 26782060) (.lf 14802866 26782060)) (.lf 18947669 34331521))) (.spC (.spT (.spC (.lf 14569078 26347298) (.lf 14569078 26347298)) (.lf 18836788 33999743)) (.spT (.spC (.lf 14470065 26070118) (.lf 14470065 26070118)) (.lf 18708771 33670556)))) (.spC (.spC (.spT (.spC (.lf 14371202 25811875) (.lf 14371202 25811875)) (.lf 18580948 33360386)) (.spT (.spC (.lf 14273344 25556003) (.lf 14273344 25556003)) (.lf 18454424 33053113))) (.spC (.spT (.spC (.lf 14046621 25294322) (.lf 14046621 25294322)) (.lf 18346607 32747631)) (.spT (.spC (.lf 13950880 25041430) (.spT (.lf 11961257 21255900) (.lf 14046247 24986935))) (.lf 18221557 32443938))))) (.spC (.spC (.spC (.spT (.spC (.lf 13879148 24811181) (.spT (.lf 11876672 21038762) (.lf 13946917 24743412))) (.lf 18127867 32175627)) (.spT (.spC (.spT (.lf 11841709 20925203) (.lf 13905860 24618947)) (.spT (.lf 11795811 20824985) (.lf 13851961 24504412))) (.lf 18021959 31893206))) (.spC (.spT (.spC (.spT (.lf 11737325 20723931) (.lf 13783281 24385115)) (.spT (.lf 11669085 20625014) (.lf 13703146 24264912))) (.lf 17863098 31628643)) (.spT (.spC (.spT (.lf 11600845 20510555) (.lf 13623011 24129167)) (.spT (.lf 11544530 20448764) (.lf 13556879 24049810))) (.lf 17689670 31368501)))) (.spC (.spC (.spT (.spC (.spT (.lf 11512636 20344724) (.lf 13519426 23935822)) (.spT (.lf 11479071 20236948) (.lf 13480010 23817576))) (.lf 17572223 31113953)) (.spT (.spC (.spT (.lf 11434319 20151483) (.lf 13427457 23718151)) (.spT (.lf 11395351 20052505) (.lf 13381696 23607018))) (.lf 17486672 30874409))) (.spC (.spT (.spC (.spT (.lf 11356555 19953502) (.lf 13336138 23495914)) (.spT (.lf 11219465 19755991) (.lf 13297144 23391928))) (.lf 17384675 30636427)) (.spT (.spC (.spT (.lf 11186649 19674179) (.lf 13258251 23299482)) (.spT (.lf 11153876 19581220) (.lf 13219408 23195902))) (.lf 17316899 30399210)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B13_sub_45_p0 c4_B13_sub_45_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) c4_B13_sub_45_p2 c4_B13_sub_45_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B13_sub_45_p4 c4_B13_sub_45_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B13_sub_45_p6 c4_B13_sub_45_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B13_sub_45_p8 c4_B13_sub_45_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B13_sub_45_p10 c4_B13_sub_45_p11))))

private theorem c4_B13_sub_46_p0 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11123529 19489419) (.lf 13183442 23094267)) (.spT (.lf 11090972 19397075) (.lf 13144856 22991372))) (.lf 17202390 30159909)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p1 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11047733 19317813) (.lf 13093609 22898097)) (.spT (.lf 11015303 19225829) (.lf 13055174 22795603))) (.lf 17135324 29941945)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p2 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10983031 19143180) (.lf 13016926 22702495)) (.spT (.lf 10950760 19064394) (.lf 12978678 22613251))) (.lf 17051655 29724699)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p3 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10918855 18969635) (.lf 12940865 22508152)) (.spT (.lf 10897445 18887763) (.lf 12915491 22419343))) (.lf 16968638 29508855)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p4 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10865618 18815694) (.lf 12877769 22336959)) (.spT (.lf 10833629 18724960) (.lf 12839857 22235858))) (.lf 16902475 29310365)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p5 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10796858 18650611) (.lf 12796277 22149593)) (.spT (.lf 10725965 18582732) (.lf 12771381 22074906))) (.lf 16820105 29096201)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p6 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10744395 18493336) (.lf 12734098 21975316)) (.spT (.lf 10713040 18422980) (.lf 12696936 21894799))) (.lf 16738374 28899855)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p7 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10681685 18344885) (.lf 12659774 21806542)) (.spT (.lf 10655657 18266947) (.lf 12628927 21720169))) (.lf 16673117 28704085)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p8 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10633485 18195330) (.lf 12602648 21641367)) (.spT (.lf 10592429 18111318) (.lf 12553990 21544049))) (.lf 16608896 28526598)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p9 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10571581 18039932) (.lf 12529281 21465907)) (.spT (.lf 10502285 17973855) (.lf 12505046 21393204))) (.lf 16544144 28348530)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p10 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10473008 17854605) (.lf 12470186 21313133)) (.spT (.lf 10447402 17783789) (.lf 12439697 21233861))) (.lf 16479644 28155029)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p11 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10372087 17718130) (.lf 12407731 21159337)) (.spT (.lf 10351986 17646650) (.lf 12383685 21081187))) (.lf 16415396 27994409)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p12 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10322940 17582991) (.lf 12348937 21007891)) (.spT (.lf 10297651 17464606) (.lf 12318685 20929236))) (.lf 16351393 27802592)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p13 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10271424 17399571) (.lf 12287311 20855377)) (.spT (.lf 10251479 17334705) (.lf 12263452 20783801))) (.lf 16287645 27643222)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p14 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10231379 17268937) (.lf 12239406 20711270)) (.spT (.lf 10201579 17207665) (.lf 12203758 20639972))) (.lf 16224145 27484533)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_46_p15 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10181654 17147341) (.lf 12179922 20572944)) (.spT (.lf 10151941 17080325) (.lf 12144378 20495931))) (.lf 16176706 27326403)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_46 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11123529 19489419) (.lf 13183442 23094267)) (.spT (.lf 11090972 19397075) (.lf 13144856 22991372))) (.lf 17202390 30159909)) (.spT (.spC (.spT (.lf 11047733 19317813) (.lf 13093609 22898097)) (.spT (.lf 11015303 19225829) (.lf 13055174 22795603))) (.lf 17135324 29941945))) (.spC (.spT (.spC (.spT (.lf 10983031 19143180) (.lf 13016926 22702495)) (.spT (.lf 10950760 19064394) (.lf 12978678 22613251))) (.lf 17051655 29724699)) (.spT (.spC (.spT (.lf 10918855 18969635) (.lf 12940865 22508152)) (.spT (.lf 10897445 18887763) (.lf 12915491 22419343))) (.lf 16968638 29508855)))) (.spC (.spC (.spT (.spC (.spT (.lf 10865618 18815694) (.lf 12877769 22336959)) (.spT (.lf 10833629 18724960) (.lf 12839857 22235858))) (.lf 16902475 29310365)) (.spT (.spC (.spT (.lf 10796858 18650611) (.lf 12796277 22149593)) (.spT (.lf 10725965 18582732) (.lf 12771381 22074906))) (.lf 16820105 29096201))) (.spC (.spT (.spC (.spT (.lf 10744395 18493336) (.lf 12734098 21975316)) (.spT (.lf 10713040 18422980) (.lf 12696936 21894799))) (.lf 16738374 28899855)) (.spT (.spC (.spT (.lf 10681685 18344885) (.lf 12659774 21806542)) (.spT (.lf 10655657 18266947) (.lf 12628927 21720169))) (.lf 16673117 28704085))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10633485 18195330) (.lf 12602648 21641367)) (.spT (.lf 10592429 18111318) (.lf 12553990 21544049))) (.lf 16608896 28526598)) (.spT (.spC (.spT (.lf 10571581 18039932) (.lf 12529281 21465907)) (.spT (.lf 10502285 17973855) (.lf 12505046 21393204))) (.lf 16544144 28348530))) (.spC (.spT (.spC (.spT (.lf 10473008 17854605) (.lf 12470186 21313133)) (.spT (.lf 10447402 17783789) (.lf 12439697 21233861))) (.lf 16479644 28155029)) (.spT (.spC (.spT (.lf 10372087 17718130) (.lf 12407731 21159337)) (.spT (.lf 10351986 17646650) (.lf 12383685 21081187))) (.lf 16415396 27994409)))) (.spC (.spC (.spT (.spC (.spT (.lf 10322940 17582991) (.lf 12348937 21007891)) (.spT (.lf 10297651 17464606) (.lf 12318685 20929236))) (.lf 16351393 27802592)) (.spT (.spC (.spT (.lf 10271424 17399571) (.lf 12287311 20855377)) (.spT (.lf 10251479 17334705) (.lf 12263452 20783801))) (.lf 16287645 27643222))) (.spC (.spT (.spC (.spT (.lf 10231379 17268937) (.lf 12239406 20711270)) (.spT (.lf 10201579 17207665) (.lf 12203758 20639972))) (.lf 16224145 27484533)) (.spT (.spC (.spT (.lf 10181654 17147341) (.lf 12179922 20572944)) (.spT (.lf 10151941 17080325) (.lf 12144378 20495931))) (.lf 16176706 27326403)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B13_sub_46_p0 c4_B13_sub_46_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B13_sub_46_p2 c4_B13_sub_46_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B13_sub_46_p4 c4_B13_sub_46_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B13_sub_46_p6 c4_B13_sub_46_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B13_sub_46_p8 c4_B13_sub_46_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B13_sub_46_p10 c4_B13_sub_46_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B13_sub_46_p12 c4_B13_sub_46_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B13_sub_46_p14 c4_B13_sub_46_p15))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 14948106 27172826) (.lf 19133576 34796360)) (.spT (.lf 14889829 27006736) (.lf 19058981 34600549))) (.spT (.spC (.lf 14802866 26782060) (.lf 14802866 26782060)) (.lf 18947669 34331521))) (.spC (.spT (.spC (.lf 14569078 26347298) (.lf 14569078 26347298)) (.lf 18836788 33999743)) (.spT (.spC (.lf 14470065 26070118) (.lf 14470065 26070118)) (.lf 18708771 33670556)))) (.spC (.spC (.spT (.spC (.lf 14371202 25811875) (.lf 14371202 25811875)) (.lf 18580948 33360386)) (.spT (.spC (.lf 14273344 25556003) (.lf 14273344 25556003)) (.lf 18454424 33053113))) (.spC (.spT (.spC (.lf 14046621 25294322) (.lf 14046621 25294322)) (.lf 18346607 32747631)) (.spT (.spC (.lf 13950880 25041430) (.spT (.lf 11961257 21255900) (.lf 14046247 24986935))) (.lf 18221557 32443938))))) (.spC (.spC (.spC (.spT (.spC (.lf 13879148 24811181) (.spT (.lf 11876672 21038762) (.lf 13946917 24743412))) (.lf 18127867 32175627)) (.spT (.spC (.spT (.lf 11841709 20925203) (.lf 13905860 24618947)) (.spT (.lf 11795811 20824985) (.lf 13851961 24504412))) (.lf 18021959 31893206))) (.spC (.spT (.spC (.spT (.lf 11737325 20723931) (.lf 13783281 24385115)) (.spT (.lf 11669085 20625014) (.lf 13703146 24264912))) (.lf 17863098 31628643)) (.spT (.spC (.spT (.lf 11600845 20510555) (.lf 13623011 24129167)) (.spT (.lf 11544530 20448764) (.lf 13556879 24049810))) (.lf 17689670 31368501)))) (.spC (.spC (.spT (.spC (.spT (.lf 11512636 20344724) (.lf 13519426 23935822)) (.spT (.lf 11479071 20236948) (.lf 13480010 23817576))) (.lf 17572223 31113953)) (.spT (.spC (.spT (.lf 11434319 20151483) (.lf 13427457 23718151)) (.spT (.lf 11395351 20052505) (.lf 13381696 23607018))) (.lf 17486672 30874409))) (.spC (.spT (.spC (.spT (.lf 11356555 19953502) (.lf 13336138 23495914)) (.spT (.lf 11219465 19755991) (.lf 13297144 23391928))) (.lf 17384675 30636427)) (.spT (.spC (.spT (.lf 11186649 19674179) (.lf 13258251 23299482)) (.spT (.lf 11153876 19581220) (.lf 13219408 23195902))) (.lf 17316899 30399210)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11123529 19489419) (.lf 13183442 23094267)) (.spT (.lf 11090972 19397075) (.lf 13144856 22991372))) (.lf 17202390 30159909)) (.spT (.spC (.spT (.lf 11047733 19317813) (.lf 13093609 22898097)) (.spT (.lf 11015303 19225829) (.lf 13055174 22795603))) (.lf 17135324 29941945))) (.spC (.spT (.spC (.spT (.lf 10983031 19143180) (.lf 13016926 22702495)) (.spT (.lf 10950760 19064394) (.lf 12978678 22613251))) (.lf 17051655 29724699)) (.spT (.spC (.spT (.lf 10918855 18969635) (.lf 12940865 22508152)) (.spT (.lf 10897445 18887763) (.lf 12915491 22419343))) (.lf 16968638 29508855)))) (.spC (.spC (.spT (.spC (.spT (.lf 10865618 18815694) (.lf 12877769 22336959)) (.spT (.lf 10833629 18724960) (.lf 12839857 22235858))) (.lf 16902475 29310365)) (.spT (.spC (.spT (.lf 10796858 18650611) (.lf 12796277 22149593)) (.spT (.lf 10725965 18582732) (.lf 12771381 22074906))) (.lf 16820105 29096201))) (.spC (.spT (.spC (.spT (.lf 10744395 18493336) (.lf 12734098 21975316)) (.spT (.lf 10713040 18422980) (.lf 12696936 21894799))) (.lf 16738374 28899855)) (.spT (.spC (.spT (.lf 10681685 18344885) (.lf 12659774 21806542)) (.spT (.lf 10655657 18266947) (.lf 12628927 21720169))) (.lf 16673117 28704085))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10633485 18195330) (.lf 12602648 21641367)) (.spT (.lf 10592429 18111318) (.lf 12553990 21544049))) (.lf 16608896 28526598)) (.spT (.spC (.spT (.lf 10571581 18039932) (.lf 12529281 21465907)) (.spT (.lf 10502285 17973855) (.lf 12505046 21393204))) (.lf 16544144 28348530))) (.spC (.spT (.spC (.spT (.lf 10473008 17854605) (.lf 12470186 21313133)) (.spT (.lf 10447402 17783789) (.lf 12439697 21233861))) (.lf 16479644 28155029)) (.spT (.spC (.spT (.lf 10372087 17718130) (.lf 12407731 21159337)) (.spT (.lf 10351986 17646650) (.lf 12383685 21081187))) (.lf 16415396 27994409)))) (.spC (.spC (.spT (.spC (.spT (.lf 10322940 17582991) (.lf 12348937 21007891)) (.spT (.lf 10297651 17464606) (.lf 12318685 20929236))) (.lf 16351393 27802592)) (.spT (.spC (.spT (.lf 10271424 17399571) (.lf 12287311 20855377)) (.spT (.lf 10251479 17334705) (.lf 12263452 20783801))) (.lf 16287645 27643222))) (.spC (.spT (.spC (.spT (.lf 10231379 17268937) (.lf 12239406 20711270)) (.spT (.lf 10201579 17207665) (.lf 12203758 20639972))) (.lf 16224145 27484533)) (.spT (.spC (.spT (.lf 10181654 17147341) (.lf 12179922 20572944)) (.spT (.lf 10151941 17080325) (.lf 12144378 20495931))) (.lf 16176706 27326403)))))) = true) :=
  ⟨c4_B13_bot_s1_0, c4_B13_sub_45, c4_B13_sub_46⟩
