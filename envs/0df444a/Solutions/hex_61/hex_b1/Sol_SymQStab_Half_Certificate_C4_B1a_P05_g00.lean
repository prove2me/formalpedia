-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P05_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:37:21.844706+00:00
-- url     : https://prove2.me/submissions/42e96438-dd04-4d03-8fa1-c4ff8de99aca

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_88_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10567970 10567970) (.lf 11476507 12151951)) (.spT (.lf 10552799 10552799) (.lf 11459695 12135140))) (.lf 16899864 16899864)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10537695 10537695) (.lf 11442950 12123090)) (.spT (.lf 10522657 10522657) (.lf 11431764 12106312))) (.lf 16867353 16867353)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21971455 21971455) (.lf 23745667 25195380)) (.spT (.lf 21937101 21937101) (.lf 23699424 25149137))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10507685 10507685) (.lf 11420630 12088594)) (.spT (.lf 10492778 10492778) (.lf 11403893 12071856))) (.lf 16299948 17281669)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10477937 10477937) (.lf 11387209 12055468)) (.spT (.lf 10463159 10463159) (.lf 11370504 12038763))) (.lf 16268143 17249547)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21903114 21903114) (.lf 23668814 25104178)) (.spT (.lf 21869491 21869491) (.lf 23645700 25069507))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10448446 10448446) (.lf 11359419 12025434)) (.spT (.lf 10433797 10433797) (.lf 11348304 12008762))) (.lf 16236381 17209372)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10419211 10419211) (.lf 11337244 11996873)) (.spT (.lf 10404688 10404688) (.lf 11320612 11974698))) (.lf 16250570 17216427)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21836226 21836226) (.lf 23611051 25036216)) (.spT (.lf 21803315 21803315) (.lf 23588016 25001663))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10390227 10390227) (.lf 11305583 11958335)) (.spT (.lf 10375829 10375829) (.lf 11294564 11947316))) (.lf 16173081 17137201)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10361492 10361492) (.lf 11277968 11933998)) (.spT (.lf 10347217 10347217) (.lf 11266976 11923006))) (.lf 16187177 17144183)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_88_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21770754 21770754) (.lf 23541979 24957107)) (.spT (.lf 21738537 21738537) (.lf 23519011 24922655))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_88 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10567970 10567970) (.lf 11476507 12151951)) (.spT (.lf 10552799 10552799) (.lf 11459695 12135140))) (.lf 16899864 16899864)) (.spT (.spC (.spT (.lf 10537695 10537695) (.lf 11442950 12123090)) (.spT (.lf 10522657 10522657) (.lf 11431764 12106312))) (.lf 16867353 16867353))) (.spC (.spT (.lf 21971455 21971455) (.lf 23745667 25195380)) (.spT (.lf 21937101 21937101) (.lf 23699424 25149137)))) (.spT (.spC (.spT (.spC (.spT (.lf 10507685 10507685) (.lf 11420630 12088594)) (.spT (.lf 10492778 10492778) (.lf 11403893 12071856))) (.lf 16299948 17281669)) (.spT (.spC (.spT (.lf 10477937 10477937) (.lf 11387209 12055468)) (.spT (.lf 10463159 10463159) (.lf 11370504 12038763))) (.lf 16268143 17249547))) (.spC (.spT (.lf 21903114 21903114) (.lf 23668814 25104178)) (.spT (.lf 21869491 21869491) (.lf 23645700 25069507))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10448446 10448446) (.lf 11359419 12025434)) (.spT (.lf 10433797 10433797) (.lf 11348304 12008762))) (.lf 16236381 17209372)) (.spT (.spC (.spT (.lf 10419211 10419211) (.lf 11337244 11996873)) (.spT (.lf 10404688 10404688) (.lf 11320612 11974698))) (.lf 16250570 17216427))) (.spC (.spT (.lf 21836226 21836226) (.lf 23611051 25036216)) (.spT (.lf 21803315 21803315) (.lf 23588016 25001663)))) (.spT (.spC (.spT (.spC (.spT (.lf 10390227 10390227) (.lf 11305583 11958335)) (.spT (.lf 10375829 10375829) (.lf 11294564 11947316))) (.lf 16173081 17137201)) (.spT (.spC (.spT (.lf 10361492 10361492) (.lf 11277968 11933998)) (.spT (.lf 10347217 10347217) (.lf 11266976 11923006))) (.lf 16187177 17144183))) (.spC (.spT (.lf 21770754 21770754) (.lf 23541979 24957107)) (.spT (.lf 21738537 21738537) (.lf 23519011 24922655)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩) (by decide +kernel) c4_B1a_sub_88_p0 c4_B1a_sub_88_p1) c4_B1a_sub_88_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩) (by decide +kernel) c4_B1a_sub_88_p3 c4_B1a_sub_88_p4) c4_B1a_sub_88_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩) (by decide +kernel) c4_B1a_sub_88_p6 c4_B1a_sub_88_p7) c4_B1a_sub_88_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩) (by decide +kernel) c4_B1a_sub_88_p9 c4_B1a_sub_88_p10) c4_B1a_sub_88_p11)))

private theorem c4_B1a_sub_89_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10333003 10333003) (.lf 11248131 11906781)) (.spT (.lf 10318849 10318849) (.lf 11237157 11890320))) (.lf 16160102 17117866)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10304755 10304755) (.lf 11220710 11868751)) (.spT (.lf 10290722 10290722) (.lf 11209763 11857804))) (.lf 16120706 17078079)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21706662 21706662) (.lf 23486394 24888972)) (.spT (.lf 21675124 21675124) (.lf 23463469 24854585))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10276748 10276748) (.lf 11196395 11840637)) (.spT (.lf 10262833 10262833) (.lf 11185466 11829709))) (.lf 16093624 17046679)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10248976 10248976) (.lf 11169126 11812468)) (.spT (.lf 10235179 10235179) (.lf 11158219 11801560))) (.lf 16062267 17008366)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21643918 21643918) (.lf 23440572 24824300)) (.spT (.lf 21613040 21613040) (.lf 23406269 24789997))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10221439 10221439) (.lf 11141871 11781224)) (.spT (.lf 10207757 10207757) (.lf 11130990 11770343))) (.lf 16023072 16969883)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10194132 10194132) (.lf 11120149 11753099)) (.spT (.lf 10180565 10180565) (.lf 11103852 11742235))) (.lf 15999646 16939605)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21582487 21582487) (.lf 23373867 24756386)) (.spT (.lf 21552255 21552255) (.lf 23339645 24722163))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10167054 10167054) (.lf 11093030 11727483)) (.spT (.lf 10153599 10153599) (.lf 11076764 11711217))) (.lf 15968428 16903868)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10140200 10140200) (.lf 11065963 11699499)) (.spT (.lf 10126857 10126857) (.lf 11049729 11683265))) (.lf 15937254 16865779)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_89_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21522339 21522339) (.lf 23316874 24692184)) (.spT (.lf 21492737 21492737) (.lf 23294104 24658028))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_89 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10333003 10333003) (.lf 11248131 11906781)) (.spT (.lf 10318849 10318849) (.lf 11237157 11890320))) (.lf 16160102 17117866)) (.spT (.spC (.spT (.lf 10304755 10304755) (.lf 11220710 11868751)) (.spT (.lf 10290722 10290722) (.lf 11209763 11857804))) (.lf 16120706 17078079))) (.spC (.spT (.lf 21706662 21706662) (.lf 23486394 24888972)) (.spT (.lf 21675124 21675124) (.lf 23463469 24854585)))) (.spT (.spC (.spT (.spC (.spT (.lf 10276748 10276748) (.lf 11196395 11840637)) (.spT (.lf 10262833 10262833) (.lf 11185466 11829709))) (.lf 16093624 17046679)) (.spT (.spC (.spT (.lf 10248976 10248976) (.lf 11169126 11812468)) (.spT (.lf 10235179 10235179) (.lf 11158219 11801560))) (.lf 16062267 17008366))) (.spC (.spT (.lf 21643918 21643918) (.lf 23440572 24824300)) (.spT (.lf 21613040 21613040) (.lf 23406269 24789997))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10221439 10221439) (.lf 11141871 11781224)) (.spT (.lf 10207757 10207757) (.lf 11130990 11770343))) (.lf 16023072 16969883)) (.spT (.spC (.spT (.lf 10194132 10194132) (.lf 11120149 11753099)) (.spT (.lf 10180565 10180565) (.lf 11103852 11742235))) (.lf 15999646 16939605))) (.spC (.spT (.lf 21582487 21582487) (.lf 23373867 24756386)) (.spT (.lf 21552255 21552255) (.lf 23339645 24722163)))) (.spT (.spC (.spT (.spC (.spT (.lf 10167054 10167054) (.lf 11093030 11727483)) (.spT (.lf 10153599 10153599) (.lf 11076764 11711217))) (.lf 15968428 16903868)) (.spT (.spC (.spT (.lf 10140200 10140200) (.lf 11065963 11699499)) (.spT (.lf 10126857 10126857) (.lf 11049729 11683265))) (.lf 15937254 16865779))) (.spC (.spT (.lf 21522339 21522339) (.lf 23316874 24692184)) (.spT (.lf 21492737 21492737) (.lf 23294104 24658028)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩) (by decide +kernel) c4_B1a_sub_89_p0 c4_B1a_sub_89_p1) c4_B1a_sub_89_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩) (by decide +kernel) c4_B1a_sub_89_p3 c4_B1a_sub_89_p4) c4_B1a_sub_89_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩) (by decide +kernel) c4_B1a_sub_89_p6 c4_B1a_sub_89_p7) c4_B1a_sub_89_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩) (by decide +kernel) c4_B1a_sub_89_p9 c4_B1a_sub_89_p10) c4_B1a_sub_89_p11)))

private theorem c4_B1a_sub_90_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10113569 10113569) (.lf 11043181 11669950)) (.spT (.lf 10100337 10100337) (.lf 11032429 11659198))) (.lf 15910520 16832967)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10087159 10087159) (.lf 11015119 11639192)) (.spT (.lf 10074035 10074035) (.lf 11004341 11628414))) (.lf 15871790 16800418)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21463443 21463443) (.lf 23260260 24634248)) (.spT (.lf 21434455 21434455) (.lf 23237567 24588862))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10060965 10060965) (.lf 10988250 11610923)) (.spT (.lf 10047949 10047949) (.lf 10982872 11605545))) (.lf 15867051 16793685)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10034986 10034986) (.lf 10968027 11584313)) (.spT (.lf 10022077 10022077) (.lf 10951992 11573623))) (.lf 15843830 16763684)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21405769 21405769) (.lf 23203555 24567836)) (.spT (.lf 21377382 21377382) (.lf 23180917 24533880))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10009220 10009220) (.lf 10944114 11559311)) (.spT (.lf 9996415 9996415) (.lf 10928114 11543310))) (.lf 15835419 16727390)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9983663 9983663) (.lf 10917486 11526385)) (.spT (.lf 9970962 9970962) (.lf 10901510 11515734))) (.spC (.lf 15812302 16697571) (.lf 15812302 16697571))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21349289 21349289) (.lf 23158340 24504975)) (.spT (.lf 21321487 21321487) (.lf 23124499 24471134))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9958313 9958313) (.lf 10895753 11508044)) (.spT (.lf 9945715 9945715) (.lf 10879808 11492099))) (.spC (.lf 15780824 16684347) (.lf 15780824 16684347))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9933169 9933169) (.lf 10869105 11476356)) (.spT (.lf 9920672 9920672) (.lf 10853191 11465747))) (.spC (.lf 15749912 16653128) (.lf 15749912 16653128))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_90_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21293974 21293974) (.lf 23113137 24438888)) (.spT (.lf 21266745 21266745) (.lf 23090631 24416382))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_90 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10113569 10113569) (.lf 11043181 11669950)) (.spT (.lf 10100337 10100337) (.lf 11032429 11659198))) (.lf 15910520 16832967)) (.spT (.spC (.spT (.lf 10087159 10087159) (.lf 11015119 11639192)) (.spT (.lf 10074035 10074035) (.lf 11004341 11628414))) (.lf 15871790 16800418))) (.spC (.spT (.lf 21463443 21463443) (.lf 23260260 24634248)) (.spT (.lf 21434455 21434455) (.lf 23237567 24588862)))) (.spT (.spC (.spT (.spC (.spT (.lf 10060965 10060965) (.lf 10988250 11610923)) (.spT (.lf 10047949 10047949) (.lf 10982872 11605545))) (.lf 15867051 16793685)) (.spT (.spC (.spT (.lf 10034986 10034986) (.lf 10968027 11584313)) (.spT (.lf 10022077 10022077) (.lf 10951992 11573623))) (.lf 15843830 16763684))) (.spC (.spT (.lf 21405769 21405769) (.lf 23203555 24567836)) (.spT (.lf 21377382 21377382) (.lf 23180917 24533880))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10009220 10009220) (.lf 10944114 11559311)) (.spT (.lf 9996415 9996415) (.lf 10928114 11543310))) (.lf 15835419 16727390)) (.spT (.spC (.spT (.lf 9983663 9983663) (.lf 10917486 11526385)) (.spT (.lf 9970962 9970962) (.lf 10901510 11515734))) (.spC (.lf 15812302 16697571) (.lf 15812302 16697571)))) (.spC (.spT (.lf 21349289 21349289) (.lf 23158340 24504975)) (.spT (.lf 21321487 21321487) (.lf 23124499 24471134)))) (.spT (.spC (.spT (.spC (.spT (.lf 9958313 9958313) (.lf 10895753 11508044)) (.spT (.lf 9945715 9945715) (.lf 10879808 11492099))) (.spC (.lf 15780824 16684347) (.lf 15780824 16684347))) (.spT (.spC (.spT (.lf 9933169 9933169) (.lf 10869105 11476356)) (.spT (.lf 9920672 9920672) (.lf 10853191 11465747))) (.spC (.lf 15749912 16653128) (.lf 15749912 16653128)))) (.spC (.spT (.lf 21293974 21293974) (.lf 23113137 24438888)) (.spT (.lf 21266745 21266745) (.lf 23090631 24416382)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩) (by decide +kernel) c4_B1a_sub_90_p0 c4_B1a_sub_90_p1) c4_B1a_sub_90_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩) (by decide +kernel) c4_B1a_sub_90_p3 c4_B1a_sub_90_p4) c4_B1a_sub_90_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩) (by decide +kernel) c4_B1a_sub_90_p6 c4_B1a_sub_90_p7) c4_B1a_sub_90_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩) (by decide +kernel) c4_B1a_sub_90_p9 c4_B1a_sub_90_p10) c4_B1a_sub_90_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10567970 10567970) (.lf 11476507 12151951)) (.spT (.lf 10552799 10552799) (.lf 11459695 12135140))) (.lf 16899864 16899864)) (.spT (.spC (.spT (.lf 10537695 10537695) (.lf 11442950 12123090)) (.spT (.lf 10522657 10522657) (.lf 11431764 12106312))) (.lf 16867353 16867353))) (.spC (.spT (.lf 21971455 21971455) (.lf 23745667 25195380)) (.spT (.lf 21937101 21937101) (.lf 23699424 25149137)))) (.spT (.spC (.spT (.spC (.spT (.lf 10507685 10507685) (.lf 11420630 12088594)) (.spT (.lf 10492778 10492778) (.lf 11403893 12071856))) (.lf 16299948 17281669)) (.spT (.spC (.spT (.lf 10477937 10477937) (.lf 11387209 12055468)) (.spT (.lf 10463159 10463159) (.lf 11370504 12038763))) (.lf 16268143 17249547))) (.spC (.spT (.lf 21903114 21903114) (.lf 23668814 25104178)) (.spT (.lf 21869491 21869491) (.lf 23645700 25069507))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10448446 10448446) (.lf 11359419 12025434)) (.spT (.lf 10433797 10433797) (.lf 11348304 12008762))) (.lf 16236381 17209372)) (.spT (.spC (.spT (.lf 10419211 10419211) (.lf 11337244 11996873)) (.spT (.lf 10404688 10404688) (.lf 11320612 11974698))) (.lf 16250570 17216427))) (.spC (.spT (.lf 21836226 21836226) (.lf 23611051 25036216)) (.spT (.lf 21803315 21803315) (.lf 23588016 25001663)))) (.spT (.spC (.spT (.spC (.spT (.lf 10390227 10390227) (.lf 11305583 11958335)) (.spT (.lf 10375829 10375829) (.lf 11294564 11947316))) (.lf 16173081 17137201)) (.spT (.spC (.spT (.lf 10361492 10361492) (.lf 11277968 11933998)) (.spT (.lf 10347217 10347217) (.lf 11266976 11923006))) (.lf 16187177 17144183))) (.spC (.spT (.lf 21770754 21770754) (.lf 23541979 24957107)) (.spT (.lf 21738537 21738537) (.lf 23519011 24922655)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10333003 10333003) (.lf 11248131 11906781)) (.spT (.lf 10318849 10318849) (.lf 11237157 11890320))) (.lf 16160102 17117866)) (.spT (.spC (.spT (.lf 10304755 10304755) (.lf 11220710 11868751)) (.spT (.lf 10290722 10290722) (.lf 11209763 11857804))) (.lf 16120706 17078079))) (.spC (.spT (.lf 21706662 21706662) (.lf 23486394 24888972)) (.spT (.lf 21675124 21675124) (.lf 23463469 24854585)))) (.spT (.spC (.spT (.spC (.spT (.lf 10276748 10276748) (.lf 11196395 11840637)) (.spT (.lf 10262833 10262833) (.lf 11185466 11829709))) (.lf 16093624 17046679)) (.spT (.spC (.spT (.lf 10248976 10248976) (.lf 11169126 11812468)) (.spT (.lf 10235179 10235179) (.lf 11158219 11801560))) (.lf 16062267 17008366))) (.spC (.spT (.lf 21643918 21643918) (.lf 23440572 24824300)) (.spT (.lf 21613040 21613040) (.lf 23406269 24789997))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10221439 10221439) (.lf 11141871 11781224)) (.spT (.lf 10207757 10207757) (.lf 11130990 11770343))) (.lf 16023072 16969883)) (.spT (.spC (.spT (.lf 10194132 10194132) (.lf 11120149 11753099)) (.spT (.lf 10180565 10180565) (.lf 11103852 11742235))) (.lf 15999646 16939605))) (.spC (.spT (.lf 21582487 21582487) (.lf 23373867 24756386)) (.spT (.lf 21552255 21552255) (.lf 23339645 24722163)))) (.spT (.spC (.spT (.spC (.spT (.lf 10167054 10167054) (.lf 11093030 11727483)) (.spT (.lf 10153599 10153599) (.lf 11076764 11711217))) (.lf 15968428 16903868)) (.spT (.spC (.spT (.lf 10140200 10140200) (.lf 11065963 11699499)) (.spT (.lf 10126857 10126857) (.lf 11049729 11683265))) (.lf 15937254 16865779))) (.spC (.spT (.lf 21522339 21522339) (.lf 23316874 24692184)) (.spT (.lf 21492737 21492737) (.lf 23294104 24658028)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10113569 10113569) (.lf 11043181 11669950)) (.spT (.lf 10100337 10100337) (.lf 11032429 11659198))) (.lf 15910520 16832967)) (.spT (.spC (.spT (.lf 10087159 10087159) (.lf 11015119 11639192)) (.spT (.lf 10074035 10074035) (.lf 11004341 11628414))) (.lf 15871790 16800418))) (.spC (.spT (.lf 21463443 21463443) (.lf 23260260 24634248)) (.spT (.lf 21434455 21434455) (.lf 23237567 24588862)))) (.spT (.spC (.spT (.spC (.spT (.lf 10060965 10060965) (.lf 10988250 11610923)) (.spT (.lf 10047949 10047949) (.lf 10982872 11605545))) (.lf 15867051 16793685)) (.spT (.spC (.spT (.lf 10034986 10034986) (.lf 10968027 11584313)) (.spT (.lf 10022077 10022077) (.lf 10951992 11573623))) (.lf 15843830 16763684))) (.spC (.spT (.lf 21405769 21405769) (.lf 23203555 24567836)) (.spT (.lf 21377382 21377382) (.lf 23180917 24533880))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10009220 10009220) (.lf 10944114 11559311)) (.spT (.lf 9996415 9996415) (.lf 10928114 11543310))) (.lf 15835419 16727390)) (.spT (.spC (.spT (.lf 9983663 9983663) (.lf 10917486 11526385)) (.spT (.lf 9970962 9970962) (.lf 10901510 11515734))) (.spC (.lf 15812302 16697571) (.lf 15812302 16697571)))) (.spC (.spT (.lf 21349289 21349289) (.lf 23158340 24504975)) (.spT (.lf 21321487 21321487) (.lf 23124499 24471134)))) (.spT (.spC (.spT (.spC (.spT (.lf 9958313 9958313) (.lf 10895753 11508044)) (.spT (.lf 9945715 9945715) (.lf 10879808 11492099))) (.spC (.lf 15780824 16684347) (.lf 15780824 16684347))) (.spT (.spC (.spT (.lf 9933169 9933169) (.lf 10869105 11476356)) (.spT (.lf 9920672 9920672) (.lf 10853191 11465747))) (.spC (.lf 15749912 16653128) (.lf 15749912 16653128)))) (.spC (.spT (.lf 21293974 21293974) (.lf 23113137 24438888)) (.spT (.lf 21266745 21266745) (.lf 23090631 24416382)))))) = true) :=
  ⟨c4_B1a_sub_88, c4_B1a_sub_89, c4_B1a_sub_90⟩
